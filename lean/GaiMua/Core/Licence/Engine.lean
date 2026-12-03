module

public import GaiMua.Req

/-!
# The licence engine: inferences, transfers and reports that need discharged hypotheses (Parts II, IV and VII)

A large share of the requirements of Parts II, IV and VII have one form: a conclusion, transfer, report or
configuration is admissible only when named hypotheses have been discharged, or is never admissible
("MUST NOT infer descent from a cartesian square", "MUST NOT report a computed value for an area at L3",
"MUST NOT apply the projection formula unless its hypotheses are discharged"). Each such requirement is a `Rule`
of the generated table `GaiMua.Licence.Table` (generated from `work/m2/licences-*.yaml`): the move it governs, the hypotheses
that license it, whether it is never licensed, and the failure identifier its chapter names.

`grant` is the gate. Its guarantee, `grant_ok`, is the content of every rule: a move is admitted only when the
rule is not a prohibition and every hypothesis it lists is among the discharged ones. The hypotheses are names of
discharged obligations; who may discharge them (a receipt, a checked certificate, a cited theorem with its
hypotheses) is decided by the gate of the obligation, not here.
-/

@[expose] public section

namespace GaiMua.Licence

structure Rule where
  /-- the move, as `chapter-test.short-name` -/
  id : String
  /-- the requirements the rule implements -/
  clauses : List String
  /-- the failure identifier of the chapter -/
  code : String
  /-- the hypotheses whose discharge licenses the move -/
  requires : List String
  /-- the move is never licensed -/
  never : Bool
  /-- the statement of the rule, for the refusal -/
  statement : String

/-- The verdict of the gate on one move. -/
def grant (r : Rule) (discharged : List String) : Except (String × String) Unit :=
  if r.never then .error (r.code, s!"{r.id}: {r.statement}")
  else match r.requires.find? (fun h => !discharged.contains h) with
    | some h => .error (r.code, s!"{r.id}: {r.statement} (undischarged: {h})")
    | none => .ok ()

/-- A move is admitted only when it is not a prohibition and every hypothesis it needs is discharged. -/
theorem grant_ok (r : Rule) (d : List String) (h : grant r d = .ok ()) :
    r.never = false ∧ ∀ x ∈ r.requires, x ∈ d := by
  unfold grant at h
  split at h
  · cases h
  · rename_i hn
    refine ⟨by simpa using hn, fun x hx => ?_⟩
    split at h
    · cases h
    · rename_i hf
      have := List.find?_eq_none.mp hf x hx
      simpa using this

/-- A prohibition is refused whatever is discharged. -/
theorem never_refused (r : Rule) (d : List String) (h : r.never = true) : (grant r d).isOk = false := by
  simp [grant, h, Except.isOk, Except.toBool]

/-- A rule with an undischarged hypothesis is refused. -/
theorem undischarged_refused (r : Rule) (d : List String) (x : String) (hx : x ∈ r.requires) (hd : x ∉ d) :
    (grant r d).isOk = false := by
  cases h : grant r d with
  | error e => rfl
  | ok u => exact absurd ((grant_ok r d h).2 x hx) hd

end GaiMua.Licence
