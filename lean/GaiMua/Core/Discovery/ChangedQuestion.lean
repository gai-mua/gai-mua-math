module

public import GaiMua.Core.Universe.Boundary

/-!
# Chapter 74: closing as a changed question (`[GM-RMD-024]`)

The four shortcuts of §74 (a deleted predicate, a forgotten invariant, a weakened equality, a renamed unknown) are
automatic failures of the event record (`GaiMua.RisingSea.checkShortcuts`). An event may take one of them
deliberately — changing the question is a legitimate research proposal — and then it closes as a changed question,
with its losses and the unrecovered original task recorded (`closeChanged`, `F-DCY-QUESTION-CHANGED`). A closure that
claims the original task was resolved after a shortcut is refused the same way.
-/

@[expose] public section

namespace GaiMua.ChangedQuestion

open Check Identity Universe

def shortcuts : List String := ["deleted-predicate", "forgotten-invariant", "weakened-equality", "renamed-unknown"]

/-- `[GM-RMD-024]`: the closure of an event that took `shortcut` deliberately. -/
@[gaimua_req "GM-RMD-024"]
def closeChanged (shortcut : String) (losses : List String) (unrecovered : String) (claimsResolved : Bool) :
    J Unit := do
  req (shortcuts.contains shortcut) "F-DCY-QUESTION-CHANGED" "shortcut" "the change is one of the four shortcuts of §74"
  req (!losses.isEmpty && !unrecovered.isEmpty) "F-DCY-QUESTION-CHANGED" "losses"
    "a changed question records its losses and the unrecovered original task"
  req (!claimsResolved) "F-DCY-QUESTION-CHANGED" "original_task" "a changed question does not resolve the original task"

/-- An accepted changed-question closure records its losses and the unrecovered task, and claims no resolution. -/
@[gaimua_req "GM-RMD-024"]
theorem closeChanged_sound {s : String} {ls : List String} {u : String} {c : Bool} (h : closeChanged s ls u c = .ok ()) :
    s ∈ shortcuts ∧ ls ≠ [] ∧ u ≠ "" ∧ c = false := by
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨h2, h⟩ := req_bind_ok h
  have h3 := req_ok h
  simp only [List.contains_iff_mem, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h1 h2 h3
  exact ⟨h1, h2.1, by simpa using h2.2, h3⟩

def code {α : Type} : J α → String
  | .error r => r.code
  | .ok _ => ""

/-- T-RSE-007: closing as a changed question with no losses recorded is refused. -/
@[gaimua_req "GM-RMD-024"]
theorem controls :
    code (closeChanged "weakened-equality" [] "decide the signature" false) = "F-DCY-QUESTION-CHANGED" ∧
    code (closeChanged "weakened-equality" ["strict equality"] "decide the signature" true) = "F-DCY-QUESTION-CHANGED" ∧
    code (closeChanged "weakened-equality" ["strict equality"] "decide the signature" false) = "" := by
  decide +kernel

end GaiMua.ChangedQuestion
