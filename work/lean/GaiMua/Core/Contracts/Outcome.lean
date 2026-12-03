module

public import GaiMua.Req

/-!
# The six terminal outcomes of an algorithm contract (Part VII)

Every algorithm of the contract matrix returns exactly one of six outcomes. They form a closed sum: no outcome is
encoded as a flag on another, and in particular an `unknown` or a `timeout` is never read as a counterexample or a
rejection. The Python orchestrator mirrors this sum with the same six tags; the tag strings below are the wire
form of both sides.
-/

@[expose] public section

namespace GaiMua

/-- The six mutually exclusive outcomes of an algorithm run. -/
inductive Outcome (α : Type) where
  | success (value : α)
  | counterexample (witness : String)
  | rejection (code : String) (detail : String)
  | unknown (reason : String)
  | timeout (budget : String)
  | internalFailure (detail : String)
  deriving Repr

namespace Outcome

/-- The wire tag of an outcome. -/
def tag {α : Type} : Outcome α → String
  | success _ => "Success"
  | counterexample _ => "Counterexample"
  | rejection _ _ => "Rejection"
  | unknown _ => "Unknown"
  | timeout _ => "Timeout"
  | internalFailure _ => "InternalFailure"

/-- The six wire tags, in constructor order. -/
def tags : List String :=
  ["Success", "Counterexample", "Rejection", "Unknown", "Timeout", "InternalFailure"]

/-- Only a `success` carries a value; the other five outcomes carry none. -/
def value? {α : Type} : Outcome α → Option α
  | success v => some v
  | _ => none

theorem tag_mem_tags {α : Type} (o : Outcome α) : o.tag ∈ tags := by
  cases o <;> simp [tag, tags]

/-- Distinct constructors have distinct tags, so the wire form never merges two outcomes. -/
theorem tags_nodup : tags.Nodup := by decide

theorem value?_isSome_iff {α : Type} (o : Outcome α) : o.value?.isSome ↔ o.tag = "Success" := by
  cases o <;> simp [value?, tag]

end Outcome
end GaiMua
