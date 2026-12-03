module

public import GaiMua.Req
public import GaiMua.Core.Bytes.Unicode

/-!
# The canonical byte profile NCB-1 (§19.2; [S01, Vol. III, §87.6, p. 9680])

Every value begins with a one-octet type tag (octets fixed by this implementation, published with the test vectors;
BACKFILL BF-002). Lengths and counts are minimal unsigned LEB128. An integer is a sign octet, then the length and
the minimal big-endian magnitude; zero is encoded once and negative zero is refused. A rational is a reduced
numerator and a strictly positive denominator. Floating point has no constructor. A set and a map are sorted by the
encodings of their members (keys) and refuse duplicates; a record orders its fields by field identifier, and an
absent field is not encoded, which is distinct from a present `null`. A sum encodes its variant before its payload.

`decode` refuses every byte string that `encode` does not produce. `gaimua.canon.ncb1` in Python is the second
implementation; the two agree on every published vector (`[GM-ART-018]`).
-/

@[expose] public section

namespace GaiMua.Ncb1

inductive Value where
  | null
  | bool (b : Bool)
  | int (i : Int)
  | rat (num : Int) (den : Int)
  | bytes (b : ByteArray)
  | text (s : String) (policy : String)
  | seq (xs : List Value)
  | set (xs : List Value)
  | map (kvs : List (Value × Value))
  | record (fields : List (Nat × Value))
  | sum (variant : Nat) (payload : Value)
  deriving Inhabited

structure Failure where
  code : String
  detail : String

abbrev R := Except Failure

def fail {α : Type} (code detail : String) : R α := .error ⟨code, detail⟩

def maxDepth : Nat := 128

/-! ## Primitive encodings -/

def leb128 (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut k := n
  -- a natural number below 2^(7*j) needs at most j groups; `n + 1` groups always suffice
  for _ in [0:n.log2 / 7 + 1] do
    let b := k % 128
    k := k / 128
    out := out.push (UInt8.ofNat (if k == 0 then b else b + 128))
  return out

/-- Minimal big-endian magnitude: no leading zero octet, and the empty string for zero. -/
def magnitude (m : Nat) : ByteArray := Id.run do
  let mut digits : List UInt8 := []
  let mut k := m
  for _ in [0:m.log2 / 8 + 1] do
    if k > 0 then
      digits := UInt8.ofNat (k % 256) :: digits
      k := k / 256
  return ⟨digits.toArray⟩

def intBody (i : Int) : ByteArray :=
  let mag := magnitude i.natAbs
  (ByteArray.empty.push (if i < 0 then 1 else 0)) ++ leb128 mag.size ++ mag

def tagged (t : UInt8) (b : ByteArray) : ByteArray := (ByteArray.empty.push t) ++ b

/-- Lexicographic order on octet strings, a proper prefix first. -/
def bytesLt (a b : ByteArray) : Bool :=
  let rec go : List UInt8 → List UInt8 → Bool
    | [], [] => false
    | [], _ :: _ => true
    | _ :: _, [] => false
    | x :: xs, y :: ys => if x < y then true else if y < x then false else go xs ys
  go a.toList b.toList

def bytesEq (a b : ByteArray) : Bool := a.toList == b.toList

def insertBytes (x : ByteArray) : List ByteArray → List ByteArray
  | [] => [x]
  | y :: ys => if bytesLt x y then x :: y :: ys else y :: insertBytes x ys

def sortBytes (xs : List ByteArray) : List ByteArray := xs.foldr insertBytes []

def insertPair (x : ByteArray × ByteArray) : List (ByteArray × ByteArray) → List (ByteArray × ByteArray)
  | [] => [x]
  | y :: ys => if bytesLt x.1 y.1 then x :: y :: ys else y :: insertPair x ys

def sortPairs (xs : List (ByteArray × ByteArray)) : List (ByteArray × ByteArray) := xs.foldr insertPair []

def insertField (x : Nat × ByteArray) : List (Nat × ByteArray) → List (Nat × ByteArray)
  | [] => [x]
  | y :: ys => if x.1 < y.1 then x :: y :: ys else y :: insertField x ys

def sortFields (xs : List (Nat × ByteArray)) : List (Nat × ByteArray) := xs.foldr insertField []

/-- Adjacent equal elements of a sorted list. -/
def hasAdjacentDup {α : Type} (eq : α → α → Bool) : List α → Bool
  | x :: y :: rest => eq x y || hasAdjacentDup eq (y :: rest)
  | _ => false

def concat (xs : List ByteArray) : ByteArray := xs.foldl (· ++ ·) ByteArray.empty

def isSurrogateFree (s : String) : Bool := s.toList.all fun c => !(0xD800 ≤ c.toNat ∧ c.toNat < 0xE000)

/-! ## Encoding -/

mutual
/-- The NCB-1 bytes of a value at nesting depth `d`; every value deeper than `maxDepth` is refused. -/
def encodeAt (d : Nat) (v : Value) : R ByteArray :=
  if d > maxDepth then fail "F-BYT-RESOURCE-BOUND" "nesting deeper than the resource profile admits" else
  match v with
  | .null => .ok (ByteArray.empty.push 0x00)
  | .bool b => .ok ((ByteArray.empty.push 0x01).push (if b then 1 else 0))
  | .int i => .ok (tagged 0x02 (intBody i))
  | .rat n den =>
    if den ≤ 0 ∨ Int.gcd n den ≠ 1 then fail "F-BYT-RATIONAL-UNREDUCED" s!"{n}/{den} is not reduced with a positive denominator"
    else .ok (tagged 0x03 (intBody n ++ intBody den))
  | .bytes b => .ok (tagged 0x04 (leb128 b.size ++ b))
  | .text s policy => do
    if !isSurrogateFree s then fail "F-BYT-TEXT-INVALID" "text is not a sequence of Unicode scalar values" else
    match Unicode.normalise s policy with
    | .error (c, m) => fail c m
    | .ok t => let u := t.toUTF8; .ok (tagged 0x05 (leb128 u.size ++ u))
  | .seq xs => do
    let es ← encodeList (d + 1) xs
    .ok (tagged 0x06 (leb128 es.length ++ concat es))
  | .set xs => do
    let es := sortBytes (← encodeList (d + 1) xs)
    if hasAdjacentDup bytesEq es then fail "F-BYT-DUPLICATE-MEMBER" "a set has two members with one canonical encoding"
    else .ok (tagged 0x07 (leb128 es.length ++ concat es))
  | .map kvs => do
    let ps := sortPairs (← encodePairs (d + 1) kvs)
    if hasAdjacentDup (fun a b => bytesEq a.1 b.1) ps then
      fail "F-BYT-DUPLICATE-MEMBER" "a map has two keys with one canonical encoding"
    else .ok (tagged 0x08 (leb128 ps.length ++ concat (ps.map fun p => p.1 ++ p.2)))
  | .record fs => do
    let ps := sortFields (← encodeFields (d + 1) fs)
    if hasAdjacentDup (fun a b => a.1 == b.1) ps then
      fail "F-BYT-DUPLICATE-MEMBER" "a record lists one field identifier twice"
    else .ok (tagged 0x09 (leb128 ps.length ++ concat (ps.map fun p => leb128 p.1 ++ p.2)))
  | .sum v p => do
    let e ← encodeAt (d + 1) p
    .ok (tagged 0x0A (leb128 v ++ e))
termination_by structural v

def encodeList (d : Nat) : List Value → R (List ByteArray)
  | [] => .ok []
  | x :: xs => do
    let e ← encodeAt d x
    let es ← encodeList d xs
    .ok (e :: es)
termination_by structural xs => xs

def encodePairs (d : Nat) : List (Value × Value) → R (List (ByteArray × ByteArray))
  | [] => .ok []
  | (k, v) :: rest => do
    let a ← encodeAt d k
    let b ← encodeAt d v
    let r ← encodePairs d rest
    .ok ((a, b) :: r)
termination_by structural xs => xs

def encodeFields (d : Nat) : List (Nat × Value) → R (List (Nat × ByteArray))
  | [] => .ok []
  | (i, v) :: rest => do
    let b ← encodeAt d v
    let r ← encodeFields d rest
    .ok ((i, b) :: r)
termination_by structural xs => xs
end

/-- The NCB-1 bytes of a value. -/
@[gaimua_req "GM-ART-012" "GM-ART-013" "GM-ART-015" "GM-ART-018"]
def encode (v : Value) : R ByteArray := encodeAt 0 v

/-! ## Strict decoding -/

structure Cursor where
  buf : ByteArray
  pos : Nat

def Cursor.remaining (c : Cursor) : Nat := c.buf.size - c.pos

def byte (c : Cursor) : R (UInt8 × Cursor) :=
  if c.pos < c.buf.size then .ok (c.buf.get! c.pos, { c with pos := c.pos + 1 })
  else fail "F-BYT-TRUNCATED" "the encoding ends inside a value"

def take (c : Cursor) (n : Nat) : R (ByteArray × Cursor) :=
  if n ≤ c.remaining then .ok (c.buf.extract c.pos (c.pos + n), { c with pos := c.pos + n })
  else fail "F-BYT-TRUNCATED" "the encoding ends inside a value"

/-- Minimal unsigned LEB128; a terminal zero group after the first is overlong. -/
def lebAux : Nat → Cursor → Nat → Nat → R (Nat × Cursor)
  | 0, _, _, _ => fail "F-BYT-TRUNCATED" "the encoding ends inside a length"
  | fuel + 1, c, acc, shift => do
    let (b, c) ← byte c
    if b == 0 && shift > 0 then fail "F-BYT-INTEGER-NONMINIMAL" "overlong LEB128" else
    let acc := acc + (b.toNat % 128) * 2 ^ shift
    if b.toNat < 128 then .ok (acc, c) else lebAux fuel c acc (shift + 7)

def leb (c : Cursor) : R (Nat × Cursor) := lebAux (c.remaining + 1) c 0 0

def intBodyDec (c : Cursor) : R (Int × Cursor) := do
  let (sign, c) ← byte c
  if sign > 1 then fail "F-BYT-MALFORMED" "integer sign octet is neither 0 nor 1" else
  let (len, c) ← leb c
  let (mag, c) ← take c len
  if mag.size > 0 && mag.get! 0 == 0 then fail "F-BYT-INTEGER-NONMINIMAL" "integer magnitude with a leading zero octet"
  else if sign == 1 && mag.size == 0 then fail "F-BYT-INTEGER-NONMINIMAL" "negative zero"
  else
    let m := mag.foldl (fun n b => n * 256 + b.toNat) 0
    .ok (if sign == 1 then -(m : Int) else m, c)

def count (c : Cursor) : R (Nat × Cursor) := do
  let (n, c) ← leb c
  if n > c.remaining then fail "F-BYT-TRUNCATED" "a count exceeds the remaining bytes" else .ok (n, c)

/-- Members of a set or keys of a map must be strictly increasing in encoding order. -/
def checkOrdered : List ByteArray → R Unit
  | a :: b :: rest =>
    if bytesEq a b then fail "F-BYT-DUPLICATE-MEMBER" "two members with one canonical encoding"
    else if bytesLt b a then fail "F-BYT-ORDER-NONCANONICAL" "members are not sorted by their encodings"
    else checkOrdered (b :: rest)
  | _ => .ok ()

mutual
/-- One value: the value, its own bytes, and the cursor after it. Fuel bounds the number of values read. -/
def decodeValue (fuel : Nat) (d : Nat) (policy : String) (c : Cursor) : R (Value × ByteArray × Cursor) :=
  match fuel with
  | 0 => fail "F-BYT-TRUNCATED" "the encoding ends inside a value"
  | fuel + 1 => do
    if d > maxDepth then fail "F-BYT-RESOURCE-BOUND" "nesting deeper than the resource profile admits" else
    let start := c.pos
    let (tag, c) ← byte c
    let (v, c) ← match tag with
      | 0x00 => .ok (Value.null, c)
      | 0x01 => do
        let (b, c) ← byte c
        if b > 1 then fail "F-BYT-MALFORMED" "boolean octet is neither 0 nor 1" else .ok (.bool (b == 1), c)
      | 0x02 => do let (i, c) ← intBodyDec c; .ok (.int i, c)
      | 0x03 => do
        let (n, c) ← intBodyDec c
        let (den, c) ← intBodyDec c
        if den ≤ 0 ∨ Int.gcd n den ≠ 1 then fail "F-BYT-RATIONAL-UNREDUCED" s!"{n}/{den}" else .ok (.rat n den, c)
      | 0x04 => do let (len, c) ← leb c; let (b, c) ← take c len; .ok (.bytes b, c)
      | 0x05 => do
        let (len, c) ← leb c
        let (raw, c) ← take c len
        match String.fromUTF8? raw with
        | none => fail "F-BYT-TEXT-INVALID" "text is not valid UTF-8"
        | some s =>
          if policy == "NFC" && Unicode.nfc s != s then fail "F-BYT-TEXT-NOT-NORMALISED" "text under NFC is not in NFC"
          else .ok (.text s policy, c)
      | 0x06 => do
        let (n, c) ← count c
        let (xs, c) ← decodeMany fuel (d + 1) policy c n
        .ok (.seq (xs.map (·.1)), c)
      | 0x07 => do
        let (n, c) ← count c
        let (xs, c) ← decodeMany fuel (d + 1) policy c n
        checkOrdered (xs.map (·.2))
        .ok (.set (xs.map (·.1)), c)
      | 0x08 => do
        let (n, c) ← count c
        let (xs, c) ← decodeMany fuel (d + 1) policy c (2 * n)
        let ps := pairUp xs
        checkOrdered (ps.map (·.1.2))
        .ok (.map (ps.map fun p => (p.1.1, p.2.1)), c)
      | 0x09 => do
        let (n, c) ← count c
        let (fs, c) ← decodeFields fuel (d + 1) policy c n none
        .ok (.record fs, c)
      | 0x0A => do
        let (variant, c) ← leb c
        let (p, _, c) ← decodeValue fuel (d + 1) policy c
        .ok (.sum variant p, c)
      | t => fail "F-BYT-UNKNOWN-TAG" s!"type tag {t} is not admitted"
    .ok (v, c.buf.extract start c.pos, c)

def decodeMany (fuel : Nat) (d : Nat) (policy : String) (c : Cursor) (k : Nat) :
    R (List (Value × ByteArray) × Cursor) :=
  match fuel, k with
  | _, 0 => .ok ([], c)
  | 0, _ + 1 => fail "F-BYT-TRUNCATED" "the encoding ends inside a value"
  | fuel + 1, k + 1 => do
    let (v, b, c) ← decodeValue fuel d policy c
    let (rest, c) ← decodeMany fuel d policy c k
    .ok ((v, b) :: rest, c)

def decodeFields (fuel : Nat) (d : Nat) (policy : String) (c : Cursor) (k : Nat) (prev : Option Nat) :
    R (List (Nat × Value) × Cursor) :=
  match fuel, k with
  | _, 0 => .ok ([], c)
  | 0, _ + 1 => fail "F-BYT-TRUNCATED" "the encoding ends inside a value"
  | fuel + 1, k + 1 => do
    let (i, c) ← leb c
    match prev with
    | some p =>
      if i == p then fail "F-BYT-DUPLICATE-MEMBER" "record fields are not in strictly increasing identifier order"
      else if i < p then fail "F-BYT-ORDER-NONCANONICAL" "record fields are not in strictly increasing identifier order"
      else pure ()
    | none => pure ()
    let (v, _, c) ← decodeValue fuel d policy c
    let (rest, c) ← decodeFields fuel d policy c k (some i)
    .ok ((i, v) :: rest, c)

def pairUp : List (Value × ByteArray) → List ((Value × ByteArray) × (Value × ByteArray))
  | a :: b :: rest => (a, b) :: pairUp rest
  | _ => []
end

/-- Decode canonical bytes; any non-canonical or trailing byte is refused. -/
@[gaimua_req "GM-ART-013"]
def decode (b : ByteArray) (policy : String := "NFC") : R Value := do
  -- each value and each list step consumes one unit of fuel and at least one byte, except the step that closes a
  -- list; twice the length plus two bounds them all
  let (v, _, c) ← decodeValue (2 * b.size + 2) 0 policy ⟨b, 0⟩
  if c.pos != b.size then fail "F-BYT-TRAILING" "bytes after the value" else .ok v

end GaiMua.Ncb1
