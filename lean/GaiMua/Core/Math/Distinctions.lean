module

public import GaiMua.Core.Math.Scheme
public import GaiMua.Core.Universe.Boundary

/-!
# Part II: distinctions the substrate keeps by type

* **Affine schemes** (`[GM-MTH-020]`). An affine scheme is its ring with the declared universe (`Affine`); two are
  identified only on a ring isomorphism checked both ways (`identifySchemes`, `identifySchemes_sound`), never on
  homeomorphic spaces. `Spec A` and `Spec A_red` for `A = 𝔽_p[x]/(x²)` have one point each and are not identified: their
  nilradicals differ (`Example`).
* **Derived morphisms and triangles** (`[GM-MTH-033]`, `[GM-MTH-034]`). A morphism carries its relation — chain map,
  homotopy class, roof, equivalence — and a chain map is not recorded as the derived morphism it induces; a triangle
  carries its distinguishedness witness and the cone's choice; cones are not composed functorially.
* **Evaluators** (`[GM-MTH-043]`, `[GM-MTH-049]`). A supported evaluator evaluates inside its declared fragment and
  reverts to obligations outside (`evaluate`); prismatic and syntomic cohomology are never evaluated, and a claimed
  comparison emits its obligations.
* **Transport, intersections, base change** (`[GM-MTH-066]`, `[GM-MTH-068]`, `[GM-MTH-069]`, `[GM-MTH-071]`). Along an
  equivalence only categorical properties move, with variance translated; an open intersection is not a fibre product
  over a cover; stability under base change is read per property; preserved and introduced information are separate.
* **Identities and dualities** (`[GM-MTH-075]`, `[GM-MTH-076]`). The four identity kinds are distinct and none is derived
  from another; reflexivity is not inferred from an adjunction; relative duality is not absolute biduality.
* **Obstruction ledger** (`[GM-SIT-044]`). The coefficient of a ledger may stop at band status; a structure group is not
  forced where only a band is established.
-/

@[expose] public section

namespace GaiMua.Distinctions

open Finite Galois Scheme Universe Identity Check

/-! ## Affine schemes -/

/-- `[GM-MTH-020]`: an affine scheme is its ring with the declared universe. -/
structure Affine where
  ring : Algebra
  universe_ : String

/-- A ring isomorphism, checked both ways: `g ∘ f` and `f ∘ g` fix the bases. -/
def isIso (A B : Algebra) (f g : List (List Nat)) : Bool :=
  isHom A B f && isHom B A g &&
    (List.range A.n).all (fun i => apply A g (f.getD i []) == A.basis i) &&
    (List.range B.n).all fun j => apply B f (g.getD j []) == B.basis j

/-- `[GM-MTH-020]`. -/
@[gaimua_req "GM-MTH-020"]
def identifySchemes (X Y : Affine) (basis : String) (f g : List (List Nat)) : R Unit := do
  need (basis == "ring_isomorphism") "F-SCH-SPACE-AS-SCHEME"
    s!"two schemes are identified by an isomorphism of their rings, not by {basis}"
  need (X.universe_ == Y.universe_) "F-SCH-SPACE-AS-SCHEME" "the two schemes are declared in different universes"
  need (isIso X.ring Y.ring f g) "F-SCH-SPACE-AS-SCHEME"
    s!"no ring isomorphism: nilradical dimensions {nilradicalDim X.ring} and {nilradicalDim Y.ring}"

@[gaimua_req "GM-MTH-020"]
theorem identifySchemes_sound {X Y : Affine} {b : String} {f g : List (List Nat)} (h : identifySchemes X Y b f g = .ok ()) :
    b = "ring_isomorphism" ∧ X.universe_ = Y.universe_ ∧ isIso X.ring Y.ring f g = true := by
  unfold identifySchemes at h
  obtain ⟨h1, h⟩ := need_bind_ok h
  obtain ⟨h2, h⟩ := need_bind_ok h
  exact ⟨by simpa using h1, by simpa using h2, need_ok h⟩

namespace Example

/-- `𝔽₃[x]/(x²)` with basis `1, x`. -/
def dualNumbers : Algebra := ⟨3, 2, [[[1, 0], [0, 1]], [[0, 1], [0, 0]]], [1, 0]⟩
/-- Its reduction `𝔽₃`. -/
def reduced : Algebra := ⟨3, 1, [[[1]]], [1]⟩

/-- The nilradicals differ, so the rings are not isomorphic although both spectra are one point. -/
example : nilradicalDim dualNumbers = 1 ∧ nilradicalDim reduced = 0 := by decide
example : (identifySchemes ⟨dualNumbers, "U0"⟩ ⟨reduced, "U0"⟩ "homeomorphic_spaces" [] []).isOk = false := by decide

end Example

/-! ## Derived morphisms and triangles -/

def relations : List String := ["chain_map", "homotopy_class", "roof", "equivalence"]

/-- `[GM-MTH-033]`: a morphism carries its relation; a chain map is not recorded as a derived morphism. -/
@[gaimua_req "GM-MTH-033"]
def recordMorphism (relation recordedAs : String) : J Unit := do
  req (relations.contains relation) "F-HOM-CHAIN-AS-DERIVED" "relation"
    "a morphism carries the relation it is taken under: homotopy, a roof of quasi-isomorphisms, or equivalence"
  req (!(relation == "chain_map" && recordedAs == "derived_morphism")) "F-HOM-CHAIN-AS-DERIVED" "recorded_as"
    "a chain map is not the derived morphism it induces; record the roof"

/-- `[GM-MTH-034]`: a triangle carries its witness; the cone records its choice; cones do not compose functorially. -/
@[gaimua_req "GM-MTH-034"]
def recordTriangle (witness coneChoice : String) (composeFunctorially : Bool) : J Unit := do
  req (!witness.isEmpty && !coneChoice.isEmpty) "F-HOM-CONE-FUNCTORIAL" "triangle"
    "a distinguished triangle carries the witness of its distinguishedness and the choice made in forming the cone"
  req (!composeFunctorially) "F-HOM-CONE-FUNCTORIAL" "compose" "the cone construction is not functorial"

/-! ## Evaluators -/

structure Evaluator where
  operation : String
  inputClass : String
  fragment : List String
  deriving DecidableEq, Repr

inductive Evaluation where
  | value (v : String)
  | obligations (os : List String)
  deriving DecidableEq, Repr

def neverEvaluated : List String := ["prismatic_cohomology", "syntomic_cohomology"]

/-- `[GM-MTH-043]`, `[GM-MTH-049]`. -/
@[gaimua_req "GM-MTH-043" "GM-MTH-049"]
def evaluate (ev : Evaluator) (input value : String) : J Evaluation := do
  req (!neverEvaluated.contains ev.operation) "F-PRX-PRISMATIC-EVALUATED" "operation"
    s!"{ev.operation} is not evaluated; a claimed comparison emits its obligations"
  req (!ev.operation.isEmpty && !ev.inputClass.isEmpty) "F-SIX-EVALUATOR-ESCAPE" "evaluator"
    "a supported evaluator declares its operation, input class and fragment"
  pure (if ev.fragment.contains input then .value value
    else .obligations [s!"{ev.operation} on {input}: outside the fragment {ev.fragment}; generate the obligations"])

@[gaimua_req "GM-MTH-043"]
theorem evaluate_outside {ev : Evaluator} {i v : String} {r : Evaluation} (h : evaluate ev i v = .ok r)
    (hi : i ∉ ev.fragment) : ∃ os, r = .obligations os := by
  unfold evaluate at h
  obtain ⟨_, h⟩ := req_bind_ok h
  obtain ⟨_, h⟩ := req_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  simp [hi]

def prismaticObligations : List String :=
  ["the prism and its Frobenius lift", "the base-change comparison", "the Nygaard filtration", "the étale comparison"]

/-- `[GM-MTH-049]`: a claimed prismatic comparison returns its obligations. -/
@[gaimua_req "GM-MTH-049"]
def claimComparison (requestedValue : Bool) : J (List String) :=
  if requestedValue then refuse "F-PRX-PRISMATIC-EVALUATED" "value" "no value is returned for prismatic cohomology"
  else .ok prismaticObligations

/-! ## Transport, intersections, base change -/

/-- `[GM-MTH-066]`. -/
@[gaimua_req "GM-MTH-066"]
def transportProperty (refersTo : List String) (variance : String) : J Unit := do
  req (!refersTo.any (["elements", "underlying_set", "presentation"].contains ·)) "F-SCH-PROPERTY-DECIDED" "property"
    "only properties expressible in categorical terms are transported along an equivalence"
  req (variance == "translated") "F-SCH-PROPERTY-DECIDED" "variance" "the variance is translated along the equivalence"

/-- `[GM-MTH-068]`. -/
@[gaimua_req "GM-MTH-068"]
def recordIntersection (kind recordedAs : String) : J Unit :=
  req (kind == recordedAs) "F-SCH-PROPERTY-DECIDED" "kind"
    s!"a {kind} is not recorded as a {recordedAs}: a literal open intersection and a fibre product over a cover differ"

/-- `[GM-MTH-069]`. -/
@[gaimua_req "GM-MTH-069"]
def stability (property stabilityOf : String) (hypotheses : List String) : J Unit := do
  req (property == stabilityOf) "F-SCH-PROPERTY-DECIDED" "property"
    s!"the base-change stability of {stabilityOf} is not applied to {property}"
  req (!hypotheses.isEmpty) "F-SCH-PROPERTY-DECIDED" "hypotheses" "stability is read from the hypotheses stated for the property"

/-- `[GM-MTH-071]`. -/
@[gaimua_req "GM-MTH-071"]
def baseChange (preserved introduced : List String) (claimedPreserved : List String) : J Unit :=
  req (claimedPreserved.all fun x => preserved.contains x && !introduced.contains x) "F-SCH-PROPERTY-DECIDED" "preserved"
    "information introduced by a base change is not recorded as preserved by it"

/-! ## Identities and dualities -/

inductive IdentityKind where
  | projectionFormula | beckChevalley | baseChangeIso | duality
  deriving DecidableEq, Repr

def IdentityKind.ofTag? : String → Option IdentityKind
  | "projection_formula" => some .projectionFormula
  | "beck_chevalley" => some .beckChevalley
  | "base_change_isomorphism" => some .baseChangeIso
  | "duality" => some .duality
  | _ => none

/-- `[GM-MTH-075]`: an identity is established only from its own kind. -/
@[gaimua_req "GM-MTH-075"]
def derive (from_ to : IdentityKind) : J Unit :=
  req (from_ == to) "F-SIX-THEOREM-INEXACT" "identity"
    "the projection formula, Beck–Chevalley, base-change isomorphism and duality are four statements; none is derived from another"

/-- `[GM-MTH-076]`. -/
@[gaimua_req "GM-MTH-076"]
def inferReflexivity (basis : String) (claim : String) : J Unit := do
  req (basis != "adjunction_of_exceptional_functors") "F-SIX-THEOREM-INEXACT" "basis"
    "reflexivity of objects is not inferred from an adjunction between exceptional functors"
  req (claim != "absolute_biduality_from_relative") "F-SIX-THEOREM-INEXACT" "claim"
    "relative duality is distinct from absolute biduality"

/-! ## Obstruction ledger -/

inductive Coefficient where
  | band (b : String)
  | structureGroup (g : String)
  deriving DecidableEq, Repr

/-- `[GM-SIT-044]`: a ledger stops at band status unless a structure group is established. -/
@[gaimua_req "GM-SIT-044"]
def ledgerCoefficient (established : Coefficient) (forced : Option String) : J Coefficient :=
  match established, forced with
  | .band _, some g => refuse "F-DSC-STACK-DECIDED" "coefficient"
      s!"only a band is established; the structure group {g} is not forced"
  | c, _ => .ok c

end GaiMua.Distinctions
