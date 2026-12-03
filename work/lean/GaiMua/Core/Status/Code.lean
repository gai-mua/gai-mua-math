module

public import GaiMua.Core.Status.Basic

/-!
# The wire form of a status code (Chapter 4, `[GM-STS-005]`, `[GM-STS-013]`)

A status on the wire is exactly one of the seven one-letter strings. A composite encoding such as `D/O` or `R+C`
is refused with `F-STS-COMPOSITE`, and any other string with `F-STS-INVALID-CONSTRUCTOR`: there is no runtime
value between two codes. The two functions below are mutually inverse on the seven codes.
-/

@[expose] public section

namespace GaiMua.Status

def toWire : Status → String
  | E => "E" | S => "S" | D => "D" | R => "R" | C => "C" | O => "O" | Q => "Q"

def all : List Status := [E, S, D, R, C, O, Q]

def isCompositeSeparator (c : Char) : Bool := c == '/' || c == '+' || c == '|' || c == ',' || c == '&'

/-- Read a status code; the error is the failure code and a diagnostic. -/
def ofWire (s : String) : Except (String × String) Status :=
  match all.find? (fun c => c.toWire == s) with
  | some c => .ok c
  | none =>
    if s.toList.any isCompositeSeparator then .error ("F-STS-COMPOSITE", s!"'{s}' is a composite status encoding")
    else .error ("F-STS-INVALID-CONSTRUCTOR", s!"'{s}' is not one of E S D R C O Q")

/-- Every code reads back from its wire form. -/
@[gaimua_req "GM-STS-005"]
theorem ofWire_toWire (c : Status) : ofWire c.toWire = .ok c := by
  cases c <;> rfl

/-- The wire forms are pairwise distinct, so no two codes share a value. -/
@[gaimua_req "GM-STS-005"]
theorem toWire_injective (a b : Status) (h : a.toWire = b.toWire) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [toWire] at h)

/-- A string containing a composite separator is never read as a status. -/
@[gaimua_req "GM-STS-005" "GM-STS-013"]
theorem ofWire_composite (s : String) (h : s.toList.any isCompositeSeparator = true) :
    ∃ e, ofWire s = .error e := by
  unfold ofWire
  cases hf : all.find? (fun c => c.toWire == s) with
  | none => simp [h]
  | some c =>
    have hc : c.toWire = s := by
      have := List.find?_some hf
      simpa using this
    subst hc
    cases c <;> simp [toWire, isCompositeSeparator] at h

end GaiMua.Status
