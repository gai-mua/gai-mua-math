module

public import GaiMua.Req

/-!
# The seven epistemic status codes and their composition (Chapter 4, `[GM-STS-003]`)

The seven codes are a tagged union, not a ladder of belief (`[GM-STS-002]`). What is ordered here is
*admissibility as a premise*: `E` may stand wherever any code may, `Q` may stand only where `Q` may, and the five
codes `S D R C O` are pairwise incomparable. The composition of premises is their meet in this order, and the
three theorems below are the content of `[GM-STS-003]`: a conclusion is never above any of its premises, it is `E`
only when every premise is `E`, and one `Q` premise makes the conclusion `Q`.
-/

@[expose] public section

namespace GaiMua

inductive Status where
  | E | S | D | R | C | O | Q
  deriving DecidableEq, Repr

namespace Status

/-- `a ≼ b`: a conclusion at `a` is admissible from a premise at `b`. -/
def adm : Status → Status → Bool
  | _, E => true
  | Q, _ => true
  | a, b => a == b

instance : LE Status := ⟨fun a b => adm a b = true⟩

instance (a b : Status) : Decidable (a ≤ b) := inferInstanceAs (Decidable (adm a b = true))

theorem le_refl' (a : Status) : a ≤ a := by cases a <;> decide

theorem le_trans' (a b c : Status) : a ≤ b → b ≤ c → a ≤ c := by
  cases a <;> cases b <;> cases c <;> decide

theorem le_antisymm' (a b : Status) : a ≤ b → b ≤ a → a = b := by
  cases a <;> cases b <;> decide

/-- The meet of two codes: equal codes meet in themselves, `E` is neutral, every other pair meets in `Q`. -/
def meet : Status → Status → Status
  | E, b => b
  | a, E => a
  | a, b => if a = b then a else Q

theorem meet_le_left (a b : Status) : meet a b ≤ a := by cases a <;> cases b <;> decide
theorem meet_le_right (a b : Status) : meet a b ≤ b := by cases a <;> cases b <;> decide

theorem le_meet (c a b : Status) : c ≤ a → c ≤ b → c ≤ meet a b := by
  cases c <;> cases a <;> cases b <;> decide

/-- The status of a conclusion drawn from a list of premises. -/
def compose : List Status → Status
  | [] => E
  | p :: ps => meet p (compose ps)

/-- A conclusion is never above any of its premises. -/
@[gaimua_req "GM-STS-003"]
theorem compose_le (ps : List Status) : ∀ p ∈ ps, compose ps ≤ p := by
  induction ps with
  | nil => intro p h; cases h
  | cons q qs ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact meet_le_left _ _
    · exact le_trans' _ _ _ (meet_le_right _ _) (ih p h)

theorem meet_eq_E (a b : Status) : meet a b = E ↔ a = E ∧ b = E := by
  cases a <;> cases b <;> decide

/-- A conclusion is `E` exactly when every premise is `E`. -/
@[gaimua_req "GM-STS-003"]
theorem compose_eq_E_iff (ps : List Status) : compose ps = E ↔ ∀ p ∈ ps, p = E := by
  induction ps with
  | nil => simp [compose]
  | cons q qs ih => simp [compose, meet_eq_E, ih]

theorem meet_Q_left (b : Status) : meet Q b = Q := by cases b <;> decide

theorem meet_Q_right (a : Status) : meet a Q = Q := by cases a <;> decide

/-- One disputed premise makes the conclusion disputed. -/
@[gaimua_req "GM-STS-003"]
theorem compose_of_Q_mem (ps : List Status) (h : Q ∈ ps) : compose ps = Q := by
  induction ps with
  | nil => cases h
  | cons q qs ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact meet_Q_left _
    · simp [compose, ih h', meet_Q_right]

end Status
end GaiMua
