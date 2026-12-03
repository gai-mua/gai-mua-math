module

public import GaiMua.Core.Bytes.Ncb1
public import GaiMua.Core.Bytes.Json
public import GaiMua.Core.Bytes.Sha256

/-!
# Value descriptors (§19.5, `TestVector.typed_value`)

The implementation-independent JSON form of an NCB-1 value, read identically by `gaimua.canon.descriptor` in
Python. Integers are decimal strings in canonical form (no sign on zero, no leading zeros), so that a descriptor
carries an integer of any size inside I-JSON. The descriptor type `float` exists only to be refused: no
floating-point value enters a canonical encoding (`[GM-ART-015]`).
-/

@[expose] public section

namespace GaiMua.Descriptor

open Ncb1

def malformed {α : Type} (d : String) : R α := fail "F-BYT-DESCRIPTOR-MALFORMED" d

/-- A canonical decimal integer: `0`, or an optional `-` followed by a digit string without a leading zero. -/
def parseInt (s : String) : R Int :=
  let cs := s.toList
  let (neg, ds) := match cs with
    | '-' :: r => (true, r)
    | r => (false, r)
  if ds.isEmpty || !ds.all Char.isDigit then malformed s!"not a canonical decimal integer: {s}"
  else if ds.length > 1 && ds.head! == '0' then malformed s!"not a canonical decimal integer: {s}"
  else if neg && ds == ['0'] then malformed "not a canonical decimal integer: -0"
  else
    let m : Nat := ds.foldl (fun n c => n * 10 + (c.toNat - 48)) 0
    .ok (if neg then -(m : Int) else m)

def strField (o : Json) (k : String) : R String :=
  match o.get? k with
  | some (.str s) => .ok s
  | _ => malformed s!"missing string member '{k}'"

def natField (o : Json) (k : String) : R Nat :=
  match o.get? k with
  | some (.int i) => if i ≥ 0 then .ok i.toNat else malformed s!"member '{k}' is negative"
  | _ => malformed s!"missing natural member '{k}'"

mutual
def toValue : Nat → Json → R Value
  | 0, _ => malformed "descriptor exceeds its size bound"
  | n + 1, .obj kvs => do
    let o := Json.obj kvs
    match o.get? "t" with
    | some (.str "null") => .ok .null
    | some (.str "bool") =>
      match o.get? "v" with
      | some (.bool b) => .ok (.bool b)
      | _ => malformed "bool without a boolean 'v'"
    | some (.str "int") => do .ok (.int (← parseInt (← strField o "v")))
    | some (.str "rat") => do .ok (.rat (← parseInt (← strField o "n")) (← parseInt (← strField o "d")))
    | some (.str "float") => fail "F-BYT-FLOAT-ADMITTED" "a floating-point value enters a canonical encoding"
    | some (.str "bytes") => do
      match Hex.decode (← strField o "hex") with
      | some b => .ok (.bytes b)
      | none => malformed "bytes without lowercase hex"
    | some (.str "text") => do
      let s ← strField o "s"
      let policy := (o.getStr? "policy").getD "NFC"
      .ok (.text s policy)
    | some (.str "seq") =>
      match kvs.lookup "xs" with
      | some (.arr xs) => do .ok (.seq (← toValues n xs))
      | _ => malformed "seq without a list 'xs'"
    | some (.str "set") =>
      match kvs.lookup "xs" with
      | some (.arr xs) => do .ok (.set (← toValues n xs))
      | _ => malformed "set without a list 'xs'"
    | some (.str "map") =>
      match kvs.lookup "kvs" with
      | some (.arr ps) => do .ok (.map (← toPairs n ps))
      | _ => malformed "map without a list 'kvs'"
    | some (.str "record") =>
      match kvs.lookup "fields" with
      | some (.arr fs) => do .ok (.record (← toFields n fs))
      | _ => malformed "record without a list 'fields'"
    | some (.str "sum") =>
      match kvs.lookup "payload" with
      | some p => do .ok (.sum (← natField o "variant") (← toValue n p))
      | none => malformed "sum without a payload"
    | some (.str t) => malformed s!"unknown descriptor type '{t}'"
    | _ => malformed "a descriptor is an object with a string member 't'"
  | _ + 1, _ => malformed "a descriptor is an object with a string member 't'"

def toValues : Nat → List Json → R (List Value)
  | _, [] => .ok []
  | 0, _ :: _ => malformed "descriptor exceeds its size bound"
  | n + 1, x :: xs => do .ok ((← toValue n x) :: (← toValues n xs))

def toPairs : Nat → List Json → R (List (Value × Value))
  | _, [] => .ok []
  | 0, _ :: _ => malformed "descriptor exceeds its size bound"
  | n + 1, .arr [k, v] :: rest => do .ok ((← toValue n k, ← toValue n v) :: (← toPairs n rest))
  | _ + 1, _ :: _ => malformed "a map entry is a pair"

def toFields : Nat → List Json → R (List (Nat × Value))
  | _, [] => .ok []
  | 0, _ :: _ => malformed "descriptor exceeds its size bound"
  | n + 1, .arr [.int i, v] :: rest => do
    if i < 0 then malformed "a field identifier is negative" else
    .ok ((i.toNat, ← toValue n v) :: (← toFields n rest))
  | _ + 1, _ :: _ => malformed "a record field is a pair"
end


/-- The number of nodes and list cells of a JSON value: a sufficient fuel for `toValue`. -/
def size : Json → Nat
  | .arr xs => 1 + sizeList xs
  | .obj kvs => 1 + sizeMembers kvs
  | _ => 1
where
  sizeList : List Json → Nat
    | [] => 1
    | x :: xs => 1 + size x + sizeList xs
  sizeMembers : List (String × Json) → Nat
    | [] => 1
    | (_, v) :: kvs => 1 + size v + sizeMembers kvs

/-- Read a descriptor. -/
def read (j : Json) : R Value := toValue (2 * size j + 2) j

end GaiMua.Descriptor
