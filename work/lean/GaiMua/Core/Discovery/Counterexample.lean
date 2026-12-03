module

public import GaiMua.Core.Universe.Boundary

/-!
# Chapter 78: counterexamples and small models — the counterexample-or-unknown sum

A counterexample search returns one of two things, never truth: a certified counterexample or a bounded unknown;
every partial, unsupported or failed search has its own constructor (`Result`). The judgments below return their
record or a typed failure of §78.6.

* **The sum** (`[GM-RMD-076]`, `[GM-RMD-085]`): `Result` has no constructor for truth; a bounded unknown is issued only
  by a completed search with declared coverage (`boundedUnknown`).
* **The certificate** (`[GM-RMD-077]`, `[GM-RMD-078]`, `[GM-RMD-086]`): the three questions of §78.1.1 answered in
  order, an independent evaluator, the failing location in the form its claim shape requires, the immutable target
  and environment bindings and the three fixed epistemic fields (`certify`, `certify_sound`).
* **Phases** (`[GM-RMD-079]`): five disjoint phase results; a phase's success is not another's (`phaseReads`).
* **Bounds and symmetry** (`[GM-RMD-080]`, `[GM-RMD-081]`): the coverage record, and the soundness obligation of every
  symmetry rule (`coverage`).
* **Classes** (`[GM-RMD-082]`, `[GM-RMD-087]`): a witness in a reduced class, for a weaker antecedent or outside the
  declared class does not refute the original claim; a floating-point discrepancy is a candidate (`transfer`).
* **Completeness** (`[GM-RMD-083]`, `[GM-RMD-084]`, `[GM-RMD-088]`): three separately named claims; exhaustion is not
  a proof; a completeness package names every part and is never reused beyond its bound; survival is attention-worthy,
  not evidence (`readExhaustion`, `package`).
-/

@[expose] public section

namespace GaiMua.Counterexample

open Check Identity Universe

/-! ## The counterexample-or-unknown sum -/

inductive Result where
  | certified (digest : String)
  | boundedUnknown (coverage : String)
  | encodingFailure | decodeFailure | unsupportedBackend | timeout | budgetExhausted | partial_ | rejected (code : String)
  deriving DecidableEq, Repr

/-- `[GM-RMD-076]`: no constructor of `Result` reports truth. -/
def Result.reportsTruth : Result → Bool := fun _ => false

/-- **No branch returns truth.** -/
@[gaimua_req "GM-RMD-076"]
theorem no_truth (r : Result) : r.reportsTruth = false := rfl

/-- `[GM-RMD-085]`: a bounded unknown, issued only by a completed search with declared coverage; `relabelled` is the
outcome it would replace (a backend unknown, a timeout, an unsupported backend, a budget exhaustion, a partial search). -/
@[gaimua_req "GM-RMD-076" "GM-RMD-085"]
def boundedUnknown (completed : Bool) (coverage relabelled : String) : J Result := do
  req (completed && !coverage.isEmpty && relabelled.isEmpty) "F-CEX-UNKNOWN-FORGED" "result"
    "a bounded unknown is emitted only by a valid completed search with declared coverage"
  pure (.boundedUnknown coverage)

/-! ## The certificate -/

def shapes : List String := ["universal", "implication", "equality", "homomorphism"]

structure Witness where
  shape : String
  location : List String
  deriving Repr

/-- The failing location a claim shape requires. -/
def Witness.locates (w : Witness) : Bool :=
  match w.shape with
  | "universal" => w.location.contains "quantified-values" && w.location.contains "false-body"
  | "implication" => w.location.contains "verified-antecedent" && w.location.contains "falsified-consequent"
  | "equality" => w.location.contains "left-value" && w.location.contains "right-value"
  | "homomorphism" => w.location.contains "inputs" && w.location.contains "unequal-results"
  | _ => false

structure Evidence where
  backendFound : Bool
  decodesInClass : Bool
  claimFalsified : Bool
  evaluatorSharesSolver : Bool
  declaredNonIndependent : Bool
  witness : Witness
  targetBinding : String
  environmentBinding : String
  fragment : String
  deriving Repr

/-- `[GM-RMD-077]`, `[GM-RMD-078]`, `[GM-RMD-086]`: seal a counterexample certificate. -/
@[gaimua_req "GM-RMD-077" "GM-RMD-078" "GM-RMD-086"]
def certify (e : Evidence) (digest : String) : J Result := do
  req (e.decodesInClass && e.claimFalsified) "F-CEX-SAT-TOKEN" "certificate"
    "a backend result alone is not a counterexample; the model decodes in the class and falsifies the claim"
  req e.backendFound "F-CEX-DECODE-FAILURE" "candidate" "the three questions are answered in order"
  req (!e.evaluatorSharesSolver || e.declaredNonIndependent) "F-CEX-SHARED-EVALUATOR" "evaluator"
    "the evaluator does not share the producer's solver path unless the artifact is declared non-independent"
  req (shapes.contains e.witness.shape && e.witness.locates) "F-CEX-NO-FAILING-LOCATION" "witness"
    "the witness identifies the failing location in the form its claim shape requires"
  req (!e.targetBinding.isEmpty && !e.environmentBinding.isEmpty && !e.fragment.isEmpty) "F-CEX-WITNESS-RESEALED"
    "binding" "the certificate carries immutable target, environment and fragment bindings"
  pure (.certified digest)

/-- An accepted certificate answered all three questions, located the failure, and was evaluated independently or
declared non-independent. -/
@[gaimua_req "GM-RMD-077" "GM-RMD-078"]
theorem certify_sound {e : Evidence} {d : String} {r : Result} (h : certify e d = .ok r) :
    e.backendFound = true ∧ e.decodesInClass = true ∧ e.claimFalsified = true ∧ e.witness.locates = true ∧
      (e.evaluatorSharesSolver = true → e.declaredNonIndependent = true) := by
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨h2, h⟩ := req_bind_ok h
  obtain ⟨h3, h⟩ := req_bind_ok h
  obtain ⟨h4, -⟩ := req_bind_ok h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h1 h3 h4
  refine ⟨h2, h1.1, h1.2, h4.2, fun hs => ?_⟩
  rcases h3 with h3 | h3 <;> simp_all

/-- The three fixed epistemic fields of a certificate (`[GM-RMD-086]`): status, proof receipt, promotion eligibility;
a status change by recomputing the self-digest is refused. -/
@[gaimua_req "GM-RMD-086"]
def statusChange (byRecomputedDigest : Bool) : J Unit :=
  req (!byRecomputedDigest) "F-CEX-WITNESS-RESEALED" "status" "recomputing a self-digest authorises no status change"

/-! ## Phases, bounds, symmetry -/

def phases : List String := ["compile", "produce-candidates", "decode-and-check", "evaluate", "seal"]

/-- `[GM-RMD-079]`: the success of phase `of` read as the success of phase `as`. -/
@[gaimua_req "GM-RMD-079"]
def phaseReads (of as : String) : J Unit :=
  req (phases.contains of && of == as) "F-CEX-PHASE-COLLAPSE" "phase" "one phase's success is not another's"

/-- `[GM-RMD-080]`, `[GM-RMD-081]`: the coverage record of a bounded search, and the soundness of its symmetry rules
(each rule with a receipt, `true`, or an open obligation, `false`). -/
@[gaimua_req "GM-RMD-080" "GM-RMD-081"]
def coverage (record : List String) (symmetry : List Bool) (claimsExhausted : Bool) : J Unit := do
  req (["sizes_visited", "sizes_skipped", "symmetry_reductions", "constraints", "next_cursor"].all record.contains)
    "F-CEX-BOUND-MUTATED" "coverage" "the record substantiates the coverage it reports"
  req (!claimsExhausted || symmetry.all id) "F-CEX-UNVERIFIED-PRUNING" "symmetry"
    "a search with an open pruning obligation returns a rejection naming it, not a bounded unknown"

/-! ## Classes and transfer -/

/-- `[GM-RMD-082]`, `[GM-RMD-087]`: report a witness found in `witnessClass` against a claim of `claimClass`. -/
@[gaimua_req "GM-RMD-082" "GM-RMD-087"]
def transfer (claimClass witnessClass : String) (bridge weakerAntecedent outsideClass floating : Bool) : J Unit := do
  req (!floating) "F-CEX-FLOAT-AS-CERTIFIED" "witness" "a floating-point discrepancy alone is reported as a candidate"
  req (!outsideClass) "F-CEX-OUTSIDE-CLASS" "witness" "the witness model lies in the declared class"
  req (!weakerAntecedent) "F-CEX-WEAKER-ANTECEDENT" "witness" "a witness for a weaker antecedent refutes that one only"
  req (claimClass == witnessClass || bridge) "F-CEX-REDUCTION-TRANSFER" "class"
    "a witness in a reduced class refutes the original claim only through a proved preservation and reflection bridge"

/-! ## Completeness -/

def claims : List String := ["enumerator-completeness", "symmetry-reduced-completeness", "small-model-completeness"]

/-- `[GM-RMD-083]`, `[GM-RMD-088]`: the reading of an exhausted bounded search. -/
@[gaimua_req "GM-RMD-083" "GM-RMD-088"]
def readExhaustion (reading : String) (semanticTheorem : Bool) : J Unit := do
  req (!["proved", "true", "evidence"].contains reading) "F-CEX-EXHAUSTION-AS-PROOF" "reading"
    "survival of a bounded search is attention-worthy, not evidence, and an exhausted search is not a proof"
  req (reading != "small-model-theorem" || semanticTheorem) "F-CEX-COMPLETENESS-FORGED" "reading"
    "a semantic small-model theorem is not derived from enumerator or symmetry coverage"

def packageParts : List String :=
  ["theorems", "fragment", "model_class", "bound_function", "preservation", "reflection", "fidelity", "receipts",
   "axiom_closure", "excluded_cases"]

/-- `[GM-RMD-084]`: a completeness package, the parts it names, and the bound it is applied at. -/
@[gaimua_req "GM-RMD-084"]
def package (parts : List String) (assumed : List String) (declaredBound appliedBound : Nat) : J Unit := do
  req (packageParts.all parts.contains && assumed.isEmpty) "F-CEX-COMPLETENESS-FORGED" "package"
    "the package names every part, each independently proved, none assumed"
  req (appliedBound ≤ declaredBound) "F-CEX-COMPLETENESS-GENERALIZED" "bound" "a package is not reused beyond its bound"

/-! ## Controls (decided by the kernel), one per conformance test of §78.9 -/

def code {α : Type} : J α → String
  | .error r => r.code
  | .ok _ => ""

def wit : Witness := ⟨"universal", ["quantified-values", "false-body"]⟩
def ev : Evidence := ⟨true, true, true, false, false, wit, "t", "env", "frag"⟩

/-- T-CEX-001 to T-CEX-013. -/
@[gaimua_req "GM-RMD-076" "GM-RMD-077" "GM-RMD-078" "GM-RMD-079" "GM-RMD-080" "GM-RMD-081" "GM-RMD-082" "GM-RMD-083"
  "GM-RMD-084" "GM-RMD-085" "GM-RMD-086" "GM-RMD-087" "GM-RMD-088"]
theorem controls :
    code (certify { ev with decodesInClass := false } "d") = "F-CEX-SAT-TOKEN" ∧
    code (certify { ev with evaluatorSharesSolver := true } "d") = "F-CEX-SHARED-EVALUATOR" ∧
    code (certify { ev with witness := ⟨"universal", ["false-body"]⟩ } "d") = "F-CEX-NO-FAILING-LOCATION" ∧
    code (certify ev "d") = "" ∧
    code (phaseReads "produce-candidates" "seal") = "F-CEX-PHASE-COLLAPSE" ∧
    code (coverage ["sizes_visited"] [] false) = "F-CEX-BOUND-MUTATED" ∧
    code (coverage ["sizes_visited", "sizes_skipped", "symmetry_reductions", "constraints", "next_cursor"] [false] true) =
      "F-CEX-UNVERIFIED-PRUNING" ∧
    code (transfer "groups" "abelian-groups" false false false false) = "F-CEX-REDUCTION-TRANSFER" ∧
    code (transfer "fields" "fields" false false false true) = "F-CEX-FLOAT-AS-CERTIFIED" ∧
    code (transfer "fields" "fields" false true false false) = "F-CEX-WEAKER-ANTECEDENT" ∧
    code (readExhaustion "proved" false) = "F-CEX-EXHAUSTION-AS-PROOF" ∧
    code (readExhaustion "small-model-theorem" false) = "F-CEX-COMPLETENESS-FORGED" ∧
    code (package packageParts [] 8 9) = "F-CEX-COMPLETENESS-GENERALIZED" ∧
    code (package packageParts ["fidelity"] 8 8) = "F-CEX-COMPLETENESS-FORGED" ∧
    code (boundedUnknown false "n ≤ 6" "") = "F-CEX-UNKNOWN-FORGED" ∧
    code (boundedUnknown true "n ≤ 6" "timeout") = "F-CEX-UNKNOWN-FORGED" ∧
    code (boundedUnknown true "n ≤ 6" "") = "" ∧
    code (statusChange true) = "F-CEX-WITNESS-RESEALED" := by decide +kernel

end GaiMua.Counterexample
