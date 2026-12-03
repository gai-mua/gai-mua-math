module

public import GaiMua.Req
public import GaiMua.Core.Bytes.UnicodeData
public import Std.Data.HashMap

/-!
# Unicode normalisation form C over the pinned tables (§19.3, `[GM-ART-017]`)

The algorithm of UAX #15 — full canonical decomposition (Hangul syllables algorithmically), canonical ordering of
combining marks, canonical composition — over the tables of `GaiMua.UnicodeData` (Unicode 15.0.0), which
`gaimua.canon.nfc` in Python reads verbatim. Compatibility forms are refused: NFKC maps mathematical alphanumeric
symbols onto Latin letters and would identify distinct symbols silently.
-/

@[expose] public section

namespace GaiMua.Unicode

def hexNat (s : String) : Nat :=
  s.toList.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 55)) 0

def decNat (s : String) : Nat := s.toList.foldl (fun n c => n * 10 + (c.toNat - 48)) 0

def items (s : String) : List (String × String) :=
  (s.splitOn ";").filterMap fun it =>
    match it.splitOn ":" with
    | [a, b] => some (a, b)
    | _ => none

def cccMap : Std.HashMap Nat Nat :=
  (items UnicodeData.ccc).foldl (fun m (a, b) => m.insert (hexNat a) (decNat b)) {}

def decompMap : Std.HashMap Nat (List Nat) :=
  (items UnicodeData.decomp).foldl (fun m (a, b) => m.insert (hexNat a) ((b.splitOn " ").map hexNat)) {}

def pairKey (a b : Nat) : Nat := a * 0x110000 + b

def compMap : Std.HashMap Nat Nat :=
  (items UnicodeData.comp).foldl (fun m (ab, c) =>
    match ab.splitOn " " with
    | [a, b] => m.insert (pairKey (hexNat a) (hexNat b)) (hexNat c)
    | _ => m) {}

def ccc (cp : Nat) : Nat := cccMap.getD cp 0

def sBase : Nat := 0xAC00
def lBase : Nat := 0x1100
def vBase : Nat := 0x1161
def tBase : Nat := 0x11A7
def lCount : Nat := 19
def vCount : Nat := 21
def tCount : Nat := 28
def nCount : Nat := vCount * tCount
def sCount : Nat := lCount * nCount

def decompose (cp : Nat) : List Nat :=
  if sBase ≤ cp ∧ cp < sBase + sCount then
    let s := cp - sBase
    let l := lBase + s / nCount
    let v := vBase + (s % nCount) / tCount
    let t := s % tCount
    if t == 0 then [l, v] else [l, v, tBase + t]
  else decompMap.getD cp [cp]

def composePair (a b : Nat) : Option Nat :=
  if lBase ≤ a ∧ a < lBase + lCount ∧ vBase ≤ b ∧ b < vBase + vCount then
    some (sBase + ((a - lBase) * vCount + (b - vBase)) * tCount)
  else if sBase ≤ a ∧ a < sBase + sCount ∧ (a - sBase) % tCount == 0 ∧ tBase < b ∧ b < tBase + tCount then
    some (a + (b - tBase))
  else compMap.get? (pairKey a b)

/-- Stable insertion of a non-starter into a run sorted by combining class. -/
def insertByClass (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if ccc x < ccc y then x :: y :: ys else y :: insertByClass x ys

def sortRun (run : List Nat) : List Nat := run.foldl (fun acc x => insertByClass x acc) []

/-- Canonical ordering: every maximal run of non-starters sorted stably by combining class. -/
def reorder (cps : List Nat) : List Nat :=
  let (out, run) := cps.foldl (fun (out, run) cp =>
    if ccc cp == 0 then (out ++ sortRun run.reverse ++ [cp], []) else (out, cp :: run)) ([], [])
  out ++ sortRun run.reverse

structure ComposeState where
  out : Array Nat := #[]
  starter : Option Nat := none
  /-- the class of the last character appended after the starter; `none` if nothing follows the starter -/
  lastCc : Option Nat := none

def composeStep (st : ComposeState) (cp : Nat) : ComposeState :=
  let cc := ccc cp
  let tryComp : Option ComposeState := do
    let i ← st.starter
    let ok := match st.lastCc with
      | none => true
      | some l => l != 0 && l < cc
    if ok then
      let c ← composePair st.out[i]! cp
      some { st with out := st.out.set! i c }
    else none
  match tryComp with
  | some st' => st'
  | none =>
    if cc == 0 then { out := st.out.push cp, starter := some st.out.size, lastCc := none }
    else { st with out := st.out.push cp, lastCc := some cc }

def compose (cps : List Nat) : List Nat := (cps.foldl composeStep {}).out.toList

/-- The NFC form of a string under the pinned tables. -/
@[gaimua_req "GM-ART-017"]
def nfc (s : String) : String :=
  let cps := s.toList.flatMap fun c => decompose c.toNat
  String.ofList ((compose (reorder cps)).map Char.ofNat)

/-- A declared normalisation policy: `NFC` or `PRESERVE`; compatibility forms are refused. -/
@[gaimua_req "GM-ART-017"]
def normalise (s policy : String) : Except (String × String) String :=
  if policy == "NFC" then .ok (nfc s)
  else if policy == "PRESERVE" then .ok s
  else if policy == "NFKC" || policy == "NFKD" then
    .error ("F-BYT-NFKC-APPLIED", s!"{policy} identifies distinct mathematical symbols")
  else .error ("F-BYT-NORMALISATION-UNDECLARED", s!"unknown normalisation policy '{policy}'")

end GaiMua.Unicode
