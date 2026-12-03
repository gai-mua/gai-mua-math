module

public import GaiMua.Req

/-!
# Shared vocabulary of the finite effective fragments (Part II)

A judgment of a finite fragment is a sequence of decided conditions, each refusing with the failure identifier of its
chapter. `need` is one condition; `need_ok` and `bind_ok` let a soundness theorem read every condition back out of
an accepted judgment.
-/

@[expose] public section

namespace GaiMua.Finite

/-- A judgment: success, or a failure identifier with a diagnostic. -/
abbrev R := Except (String × String)

/-- One decided condition. -/
def need (b : Bool) (code detail : String) : R Unit := if b then .ok () else .error (code, detail)

theorem need_ok {b : Bool} {c d : String} (h : need b c d = .ok ()) : b = true := by
  unfold need at h
  cases b
  · cases h
  · rfl

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {v : β} (h : (x >>= f) = .ok v) :
    ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- `need b c d >>= k` accepted: the condition held and the rest was accepted. -/
theorem need_bind_ok {α : Type} {b : Bool} {c d : String} {k : Unit → R α} {v : α}
    (h : (need b c d >>= k) = .ok v) : b = true ∧ k () = .ok v := by
  obtain ⟨u, h1, h2⟩ := bind_ok h
  exact ⟨need_ok h1, h2⟩

/-- The value at a key of an association list, with a default. -/
def at! {α : Type} (l : List (Nat × α)) (k : Nat) (d : α) : α := (l.lookup k).getD d

end GaiMua.Finite
