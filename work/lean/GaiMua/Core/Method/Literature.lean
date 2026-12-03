module

public import GaiMua.Core.Method.Registry

/-!
# The literature interface (E10; `[GM-MCL-020]`, `[GM-MCL-021]`)

An external theorem enters an argument as a **typed hypothesis**: `Lit key P` is the proposition `P` of the
literature input `key`, and a conclusion that uses it is a theorem of the form `Lit key P → Q`. Nothing is assumed
globally — there is no axiom, and the audit would refuse one — so a conclusion is unconditional exactly when no `Lit`
hypothesis appears in its statement. The kernel service reads the hypotheses of a checked statement and reports its
**dependency closure**: what is proved (the kernel's replay, the admitted axioms) and what is assumed (each `Lit`
hypothesis, with the source and status of its input, `method.closure`).

The inputs are registered here with their source and status: `published` for a result of the literature, `Q` for an
external claim not yet refereed, which may be used for analysis but never as the basis of a status above `C`.
-/

@[expose] public section

namespace GaiMua.Method

/-- The proposition `P` of the literature input `key`, as a hypothesis. -/
structure Lit (key : String) (P : Prop) : Prop where
  holds : P

theorem Lit.intro {key : String} {P : Prop} (h : P) : Lit key P := ⟨h⟩

/-- A registered literature input. -/
structure LiteratureInput where
  key : String
  statement : String
  source : String
  /-- `published`, or `Q` for an external claim not yet refereed -/
  status : String
  deriving Repr

def LiteratureInput.ok (l : LiteratureInput) : Bool :=
  !l.key.isEmpty && !l.statement.isEmpty && !l.source.isEmpty && ["published", "Q"].contains l.status

def literature : List LiteratureInput := [
  ⟨"CastelnuovoSeveri", "the intersection form on the span of the diagonal and the graph of Frobenius is negative semidefinite on the classes orthogonal to an ample class (Castelnuovo–Severi inequality)",
    "[Ext:Weil1948]; [Ext:Hartshorne1977]", "published"⟩,
  ⟨"Pringsheim", "a power series with nonnegative coefficients is singular at the positive point of its circle of convergence",
    "[Ext:Titchmarsh1939]", "published"⟩,
  ⟨"Landau", "a Dirichlet series with nonnegative coefficients is singular at the real point of its abscissa of convergence",
    "[Ext:Landau1905]", "published"⟩,
  ⟨"ExplicitFormula", "Weil's explicit formula relating the zeros of an L-function to sums over primes",
    "[Ext:Weil1952]", "published"⟩,
  ⟨"RankinSelberg", "the Rankin–Selberg convolution of an automorphic form with its conjugate has nonnegative coefficients",
    "[Ext:Rankin1939]; [Ext:Selberg1940]", "published"⟩,
  ⟨"Rallis", "the Rallis inner product formula", "[Ext:Rallis1987]", "published"⟩,
  ⟨"AlpogeGRH", "the generalised Riemann hypothesis for Dirichlet L-functions, as stated in the external Lean development",
    "[Ext:Alpoge2026]", "Q"⟩,
  ⟨"AbelianTorsionCard", "for an abelian variety of dimension g over an algebraically closed field and n prime to the characteristic, the n-torsion subgroup has n^(2g) points (kernel-replayed in M4.5-5 as GlobalTheory.T.abelianVarietyTorsionCardEqPow of the external Lean development)",
    "[Ext:Mumford1970]", "published"⟩]

def literatureOf (key : String) : Option LiteratureInput := literature.find? (·.key == key)

/-- **Every literature input is registered with its statement, source and status** (`[GM-MCL-020]`). -/
@[gaimua_req "GM-MCL-020"]
theorem literature_ok : literature.all LiteratureInput.ok = true ∧ (literature.map (·.key)).Nodup := by decide +kernel

/-- The status a conclusion may carry: `E` only without assumed literature; a conclusion resting on an external
claim (`Q`) is capped at `C` (`[GM-MCL-021]`). -/
def conclusionStatus (assumed : List String) : String :=
  if assumed.isEmpty then "E"
  else if assumed.any (fun k => (literatureOf k).any (·.status == "Q")) then "C"
  else "E-conditional"

/-- A conclusion has status `E` exactly when it assumes no literature input. -/
@[gaimua_req "GM-MCL-021"]
theorem status_unconditional_only_without_literature (assumed : List String) :
    conclusionStatus assumed = "E" ↔ assumed = [] := by
  unfold conclusionStatus
  constructor
  · intro h
    by_cases he : assumed.isEmpty = true
    · exact List.isEmpty_iff.1 he
    · simp only [he, Bool.false_eq_true, ite_false] at h
      split at h <;> simp at h
  · intro h
    subst h
    rfl

/-- A conclusion that assumes an external claim not yet refereed (status `Q`) has status `C`. -/
@[gaimua_req "GM-MCL-021"]
theorem status_external_claim_capped (k : String) (l : LiteratureInput) (rest : List String)
    (hl : literatureOf k = some l) (hq : l.status = "Q") : conclusionStatus (k :: rest) = "C" := by
  unfold conclusionStatus
  simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.any_cons, hl, Option.any_some, hq,
    beq_self_eq_true, Bool.true_or, ite_true]

end GaiMua.Method
