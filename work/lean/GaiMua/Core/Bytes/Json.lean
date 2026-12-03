module

public import GaiMua.Req

/-!
# JSON values, the strict parser and RFC 8785 canonical serialisation (Chapter 19, `[GM-ART-012]`)

JSON is the external form of evidence packages, edge records, manifests and kernel messages. The profile admitted
here is I-JSON restricted to integers: a number with a fraction or an exponent is refused (no floating-point value
enters a canonical encoding, `[GM-ART-015]`), as is an integer outside `[-(2^53-1), 2^53-1]`. The parser also
refuses duplicate object keys, lone surrogates, unescaped control characters and trailing content, so that one
document has one value.

The canonical serialisation is the JSON Canonicalization Scheme of RFC 8785: no insignificant whitespace, object
members sorted by the UTF-16 code units of their names, strings escaped exactly as ECMAScript `JSON.stringify`
escapes them, integers in shortest decimal form. Every function here is total; the parser runs on a fuel bound by
the length of its input.
-/

@[expose] public section

namespace GaiMua

/-- A JSON value. An object keeps its members in document order; the canonical order is imposed on output. -/
inductive Json where
  | null
  | bool (b : Bool)
  | int (i : Int)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

namespace Json

/-- The largest magnitude of an admitted integer, `2^53 - 1`. -/
def maxSafe : Int := 9007199254740991

def isSafeInt (i : Int) : Bool := decide (-maxSafe ≤ i) && decide (i ≤ maxSafe)

/-- The member of an object with the given name. -/
def get? (j : Json) (k : String) : Option Json :=
  match j with
  | obj kvs => kvs.lookup k
  | _ => none

def getStr? (j : Json) (k : String) : Option String :=
  match j.get? k with
  | some (str s) => some s
  | _ => none

def getInt? (j : Json) (k : String) : Option Int :=
  match j.get? k with
  | some (int i) => some i
  | _ => none

def getArr? (j : Json) (k : String) : Option (List Json) :=
  match j.get? k with
  | some (arr xs) => some xs
  | _ => none

/-! ## UTF-16 order of member names (RFC 8785 §3.2.3) -/

/-- The UTF-16 code units of a character. -/
def utf16Units (c : Char) : List Nat :=
  let v := c.toNat
  if v < 0x10000 then [v]
  else
    let w := v - 0x10000
    [0xD800 + w / 0x400, 0xDC00 + w % 0x400]

def utf16 (s : String) : List Nat := s.toList.flatMap utf16Units

/-- Lexicographic order on code-unit sequences. -/
def lexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else lexLt as bs

def keyLt (a b : String) : Bool := lexLt (utf16 a) (utf16 b)

/-- Insertion sort of rendered members by name; objects are small, and the sort is stable and total. -/
def insertSorted (kv : String × String) : List (String × String) → List (String × String)
  | [] => [kv]
  | x :: xs => if keyLt kv.1 x.1 then kv :: x :: xs else x :: insertSorted kv xs

def sortMembers (kvs : List (String × String)) : List (String × String) := kvs.foldr insertSorted []

/-! ## Serialisation -/

def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hex4 (n : Nat) : String :=
  String.ofList [hexDigit (n / 4096 % 16), hexDigit (n / 256 % 16), hexDigit (n / 16 % 16), hexDigit (n % 16)]

/-- One character of a string body, escaped as `JSON.stringify` escapes it. -/
def escapeChar (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\x08' => "\\b"
  | '\x0c' => "\\f"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | c => if c.toNat < 0x20 then "\\u" ++ hex4 c.toNat else c.toString

def quote (s : String) : String := "\"" ++ String.join (s.toList.map escapeChar) ++ "\""

def joinComma : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "," ++ joinComma xs

mutual
/-- The RFC 8785 canonical text of a value. -/
def canonical : Json → String
  | null => "null"
  | bool true => "true"
  | bool false => "false"
  | int i => toString i
  | str s => quote s
  | arr xs => "[" ++ joinComma (canonicalList xs) ++ "]"
  | obj kvs => "{" ++ joinComma ((sortMembers (canonicalMembers kvs)).map fun (k, v) => quote k ++ ":" ++ v) ++ "}"

def canonicalList : List Json → List String
  | [] => []
  | x :: xs => canonical x :: canonicalList xs

/-- Members with their values rendered, in document order. -/
def canonicalMembers : List (String × Json) → List (String × String)
  | [] => []
  | (k, v) :: kvs => (k, canonical v) :: canonicalMembers kvs
end

/-- The canonical bytes: the UTF-8 encoding of the canonical text. -/
def canonicalBytes (j : Json) : ByteArray := (canonical j).toUTF8

/-! ## The strict parser -/

/-- Parse failures carry a failure code of Chapter 19 where one applies. -/
structure ParseError where
  code : String
  detail : String
  deriving Repr

abbrev P := Except ParseError

def err {α : Type} (code detail : String) : P α := .error ⟨code, detail⟩

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

def skipWs : List Char → List Char
  | c :: cs => if isWs c then skipWs cs else c :: cs
  | [] => []

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

def hex4Val : List Char → Option (Nat × List Char)
  | a :: b :: c :: d :: rest => do
    let a ← hexVal a; let b ← hexVal b; let c ← hexVal c; let d ← hexVal d
    pure (((a * 16 + b) * 16 + c) * 16 + d, rest)
  | _ => none

/-- The body of a string after the opening quote; `acc` holds the characters read so far, reversed. -/
def parseStrBody : Nat → List Char → List Char → P (String × List Char)
  | 0, _, _ => err "F-BYT-JSON-SYNTAX" "input exhausted in string"
  | _ + 1, [], _ => err "F-BYT-JSON-SYNTAX" "unterminated string"
  | fuel + 1, c :: cs, acc =>
    if c == '"' then .ok (String.ofList acc.reverse, cs)
    else if c.toNat < 0x20 then err "F-BYT-JSON-SYNTAX" "unescaped control character in string"
    else if c != '\\' then parseStrBody fuel cs (c :: acc)
    else match cs with
      | '"' :: r => parseStrBody fuel r ('"' :: acc)
      | '\\' :: r => parseStrBody fuel r ('\\' :: acc)
      | '/' :: r => parseStrBody fuel r ('/' :: acc)
      | 'b' :: r => parseStrBody fuel r ('\x08' :: acc)
      | 'f' :: r => parseStrBody fuel r ('\x0c' :: acc)
      | 'n' :: r => parseStrBody fuel r ('\n' :: acc)
      | 'r' :: r => parseStrBody fuel r ('\r' :: acc)
      | 't' :: r => parseStrBody fuel r ('\t' :: acc)
      | 'u' :: r =>
        match hex4Val r with
        | none => err "F-BYT-JSON-SYNTAX" "malformed \\u escape"
        | some (hi, r) =>
          if 0xD800 ≤ hi ∧ hi < 0xDC00 then
            match r with
            | '\\' :: 'u' :: r' =>
              match hex4Val r' with
              | some (lo, r'') =>
                if 0xDC00 ≤ lo ∧ lo < 0xE000 then
                  parseStrBody fuel r'' (Char.ofNat (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)) :: acc)
                else err "F-BYT-JSON-SURROGATE" "high surrogate not followed by a low surrogate"
              | none => err "F-BYT-JSON-SYNTAX" "malformed \\u escape"
            | _ => err "F-BYT-JSON-SURROGATE" "lone high surrogate"
          else if 0xDC00 ≤ hi ∧ hi < 0xE000 then err "F-BYT-JSON-SURROGATE" "lone low surrogate"
          else parseStrBody fuel r (Char.ofNat hi :: acc)
      | _ => err "F-BYT-JSON-SYNTAX" "invalid escape"

def digits : List Char → List Char × List Char
  | c :: cs => if c.isDigit then let (d, r) := digits cs; (c :: d, r) else ([], c :: cs)
  | [] => ([], [])

def digitsVal (ds : List Char) : Nat := ds.foldl (fun n c => n * 10 + (c.toNat - 48)) 0

/-- A fraction (`.` and a digit) or an exponent (`e`, an optional sign and a digit) follows: the number is not an
integer. Anything else after the digits is left to the caller, as the JSON grammar does. -/
def floatFollows : List Char → Bool
  | '.' :: c :: _ => c.isDigit
  | 'e' :: r | 'E' :: r =>
    match r with
    | '+' :: c :: _ | '-' :: c :: _ => c.isDigit
    | c :: _ => c.isDigit
    | [] => false
  | _ => false

/-- An integer; fractions and exponents are refused. -/
def parseInt (cs : List Char) : P (Json × List Char) :=
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | r => (false, r)
  let (ds, rest) := digits cs
  match ds with
  | [] => err "F-BYT-JSON-SYNTAX" "expected a digit"
  | d :: tl =>
    if d == '0' && !tl.isEmpty then err "F-BYT-JSON-SYNTAX" "leading zero"
    else if floatFollows rest then err "F-BYT-FLOAT-ADMITTED" "a number with a fraction or an exponent is not admitted"
    else match rest with
      | _ =>
        let v : Int := if neg then -(digitsVal ds : Int) else digitsVal ds
        if isSafeInt v then .ok (int v, rest) else err "F-BYT-JSON-INT-RANGE" "integer outside [-(2^53-1), 2^53-1]"

def expectLit (lit : List Char) (v : Json) (cs : List Char) : P (Json × List Char) :=
  if lit.isPrefixOf cs then .ok (v, cs.drop lit.length) else err "F-BYT-JSON-SYNTAX" "invalid literal"

mutual
def parseValue (budget : Nat) : Nat → List Char → P (Json × List Char)
  | 0, _ => err "F-BYT-JSON-SYNTAX" "nesting exhausted"
  | fuel + 1, cs =>
    match skipWs cs with
    | [] => err "F-BYT-JSON-SYNTAX" "unexpected end of input"
    | '{' :: r => parseMembers budget fuel (skipWs r) [] true
    | '[' :: r => parseElems budget fuel (skipWs r) [] true
    | '"' :: r => do let (s, r) ← parseStrBody budget r []; pure (str s, r)
    | 't' :: r => expectLit ['r', 'u', 'e'] (bool true) r
    | 'f' :: r => expectLit ['a', 'l', 's', 'e'] (bool false) r
    | 'n' :: r => expectLit ['u', 'l', 'l'] null r
    | c :: r => if c == '-' || c.isDigit then parseInt (c :: r) else err "F-BYT-JSON-SYNTAX" s!"unexpected '{c}'"

def parseElems (budget : Nat) : Nat → List Char → List Json → Bool → P (Json × List Char)
  | 0, _, _, _ => err "F-BYT-JSON-SYNTAX" "nesting exhausted"
  | fuel + 1, cs, acc, first =>
    match cs with
    | ']' :: r => if first then .ok (arr [], r) else err "F-BYT-JSON-SYNTAX" "expected a value after ','"
    | _ => do
      let (v, r) ← parseValue budget fuel cs
      match skipWs r with
      | ',' :: r' => parseElems budget fuel (skipWs r') (v :: acc) false
      | ']' :: r' => .ok (arr (v :: acc).reverse, r')
      | _ => err "F-BYT-JSON-SYNTAX" "expected ',' or ']'"

def parseMembers (budget : Nat) : Nat → List Char → List (String × Json) → Bool → P (Json × List Char)
  | 0, _, _, _ => err "F-BYT-JSON-SYNTAX" "nesting exhausted"
  | fuel + 1, cs, acc, first =>
    match cs with
    | '}' :: r => if first then .ok (obj [], r) else err "F-BYT-JSON-SYNTAX" "expected a member"
    | '"' :: r => do
      let (k, r) ← parseStrBody budget r []
      if (acc.lookup k).isSome then err "F-BYT-JSON-DUPLICATE-KEY" s!"duplicate member name '{k}'" else
      match skipWs r with
      | ':' :: r => do
        let (v, r) ← parseValue budget fuel r
        match skipWs r with
        | ',' :: r' => parseMembers budget fuel (skipWs r') ((k, v) :: acc) false
        | '}' :: r' => .ok (obj ((k, v) :: acc).reverse, r')
        | _ => err "F-BYT-JSON-SYNTAX" "expected ',' or '}'"
      | _ => err "F-BYT-JSON-SYNTAX" "expected ':'"
    | _ => err "F-BYT-JSON-SYNTAX" "expected a member name"
end

/-- Parse one JSON document; trailing content other than whitespace is refused. The length of the document bounds
both the nesting and every string, so one length computation serves the whole parse. -/
def parse (s : String) : P Json := do
  let cs := s.toList
  let n := cs.length + 2
  let (v, rest) ← parseValue n n cs
  if (skipWs rest).isEmpty then pure v else err "F-BYT-JSON-SYNTAX" "trailing content"

end Json
end GaiMua
