module

public import GaiMua.Core.Universe.Boundary

/-!
# Part VII: the review items of the register built in M3

* **Reference resolution** (`[GM-ALG-024]`, ALG-001/002). A label resolves against one frozen epoch; the same label in
  two epochs gives two closures (`resolve`); an explicit non-applicability stays non-applicable, never unknown.
* **The Foundation IR** (`[GM-ALG-141]`). Six layers sealed together: identity and version, source and target binding,
  context and signature, declarations and judgments, obligations and failures, provenance and replay. A layer does not
  widen another — the declarations keep the source's scope — no unresolved obligation is dropped, and a serialised IR is
  not a proof (`checkIR`).
* **The failure algebra and the gate** (`[GM-ALG-142]`). Nine constructors; every certificate is born without proof
  status or promotion eligibility; only a counterexample with a checked witness becomes a refutation, and only through
  the migration gate ALG-004 (`refute`, `refute_sound`).
* **Benchmark freezing** (`[GM-ALG-146]`). Nine frozen fields; a score after a change is compared only under a new
  version or a declared amendment (`compareScores`).
* **Étale and Galois contracts** (`[GM-ALG-048]`, `[GM-ALG-050]`, `[GM-ALG-054]`). A contract's output is named by its
  success type (`nameOutput`); joint surjectivity of a family of maps of finite sets is certified on every point of the
  target (`jointlySurjective`, `jointlySurjective_sound`); an action-groupoid summary emits obligations without authority
  references and establishes nothing beyond them.
* **Links, the literal theory, gluing, candidate bundles, grounding** (`[GM-ALG-093]`, `[GM-ALG-094]`, `[GM-ALG-103]`,
  `[GM-ALG-144]`, `[GM-ALG-112]`).
-/

@[expose] public section

namespace GaiMua.Contracts.Review

open Check Identity Universe

/-! ## Reference resolution -/

inductive Lineage where
  | closure (refs : List String)
  | notApplicable
  | unknown
  deriving DecidableEq, Repr

/-- A registry: (epoch, label) to its lineage. -/
abbrev Registry := List ((String × String) × Lineage)

/-- `[GM-ALG-024]`. -/
@[gaimua_req "GM-ALG-024"]
def resolve (reg : Registry) (epoch label : String) (acrossEpochs : Bool) (reportAs : Option String) : J Lineage := do
  req (!acrossEpochs && !epoch.isEmpty) "F-KFC-EPOCH-COLLAPSED" "epoch"
    "a reference is resolved against one frozen epoch; a label is not identified across epochs"
  match reg.lookup (epoch, label) with
  | none => refuse "F-KFC-EPOCH-COLLAPSED" "label" s!"{label} is not registered at epoch {epoch}"
  | some l => do
    req (!(l == .notApplicable && reportAs == some "unknown")) "F-KFC-NULL-AS-UNKNOWN" "lineage"
      "an explicit non-applicability is not an unknown lineage"
    pure l

@[gaimua_req "GM-ALG-024"]
theorem resolve_sound {reg : Registry} {e lbl : String} {a : Bool} {r : Option String} {l : Lineage}
    (h : resolve reg e lbl a r = .ok l) : reg.lookup (e, lbl) = some l := by
  unfold resolve at h
  obtain ⟨_, h⟩ := req_bind_ok h
  split at h
  · simp [refuse] at h
  · rename_i l' hl
    obtain ⟨_, h⟩ := req_bind_ok h
    cases h; exact hl

/-! ## The Foundation IR -/

def irLayers : List String :=
  ["identity_and_version", "source_and_target_binding", "context_and_signature", "declarations_and_judgments",
   "obligations_and_failures", "provenance_and_replay"]

structure IR where
  layers : List String
  sourceScope : String
  declarationsScope : String
  sourceObligations : List String
  obligations : List String
  deriving DecidableEq, Repr

/-- `[GM-ALG-141]`. -/
@[gaimua_req "GM-ALG-141"]
def checkIR (ir : IR) (reportedAs : String) : J Unit := do
  req (irLayers.all ir.layers.contains && ir.layers.length == 6) "F-KFC-IR-WIDENED" "layers"
    "the six layers of the Foundation IR are sealed together"
  req (ir.declarationsScope == ir.sourceScope) "F-KFC-IR-WIDENED" "declarations"
    s!"the declarations layer widens the source's scope {ir.sourceScope} to {ir.declarationsScope}"
  req (ir.sourceObligations.all ir.obligations.contains) "F-KFC-IR-WIDENED" "obligations" "no unresolved obligation is dropped"
  req (reportedAs != "proof") "F-KFC-IR-WIDENED" "reported_as" "a serialised IR artifact is not a proof of its statement"

/-! ## The failure algebra and the migration gate -/

inductive Failure where
  | invalidInput | unsupported | rejected | counterexample (witnessChecked : Bool) | unknown | timeout
  | boundExhausted | stale | internal
  deriving DecidableEq, Repr

def Failure.ofTag? (tag : String) (checked : Bool) : Option Failure :=
  match tag with
  | "invalid_input" => some .invalidInput | "unsupported" => some .unsupported | "rejected" => some .rejected
  | "counterexample" => some (.counterexample checked) | "unknown" => some .unknown | "timeout" => some .timeout
  | "bound_exhausted" => some .boundExhausted | "stale" => some .stale | "internal" => some .internal
  | _ => none

/-- Every certificate is born with no proof status and no promotion eligibility. -/
structure Certificate where
  failure : Failure
  proofStatus : String := "none"
  promotionEligible : Bool := false
  deriving DecidableEq, Repr

/-- `[GM-ALG-142]`: a refutation is written only for a checked counterexample, and only through ALG-004. -/
@[gaimua_req "GM-ALG-142"]
def refute (c : Certificate) (via : String) : J Unit := do
  req (c.failure == .counterexample true) "F-KFC-FAILURE-AS-REFUTATION" "failure"
    "only a counterexample with a checked falsifying witness is a refutation"
  req (via == "ALG-004") "F-KFC-FAILURE-AS-REFUTATION" "via" "status is written only through the migration gate ALG-004"

@[gaimua_req "GM-ALG-142"]
theorem refute_sound {c : Certificate} {v : String} (h : refute c v = .ok ()) :
    c.failure = .counterexample true ∧ v = "ALG-004" := by
  unfold refute at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  exact ⟨by simpa using h1, by simpa using req_ok h⟩

/-! ## Benchmark freezing -/

def benchmarkFields : List String :=
  ["task", "version", "population", "split", "metric", "abstention_policy", "leakage_boundary", "resource_model",
   "reporting_semantics"]

/-- `[GM-ALG-146]`: two scores compare only under one frozen constitution. -/
@[gaimua_req "GM-ALG-146"]
def compareScores (old new : List (String × String)) (amendment : Bool) : J Unit := do
  req (benchmarkFields.all fun f => (old.lookup f).isSome && (new.lookup f).isSome) "F-DER-BENCHMARK-UNFROZEN" "fields"
    "a benchmark freezes its task, version, population, split, metric, abstention policy, leakage boundary, resource model and reporting semantics"
  let changed := benchmarkFields.filter fun f => old.lookup f != new.lookup f
  req (changed.isEmpty || amendment) "F-DER-BENCHMARK-UNFROZEN" "comparison"
    s!"{changed} changed: the new score belongs to a new version or a declared amendment and is not compared with the old"

/-! ## Étale and Galois contracts -/

/-- The success type of each contract and the names its prohibition excludes. -/
def successNames : List (String × String × List String) := [
  ("ALG-029", "FiniteFiberFunctorData", ["Galois category", "geometric fiber functor", "etale fundamental group"]),
  ("ALG-030", "FiniteQuotientPresentation", ["profinite group", "etale pi1 quotient", "reconstruction witness"]),
  ("ALG-033", "FiniteActionInertiaSignatures", ["inertia stack", "stack equivalence", "reconstruction"])]

/-- `[GM-ALG-048]`. -/
@[gaimua_req "GM-ALG-048"]
def nameOutput (contract name : String) : J String :=
  match successNames.find? (·.1 == contract) with
  | none => refuse "F-ETC-FINITE-AS-PROFINITE" "contract" s!"{contract} is not a contract of this group"
  | some (_, success, excluded) =>
    if excluded.contains name then refuse "F-ETC-FINITE-AS-PROFINITE" "name" s!"{contract} returns a {success}, not a {name}"
    else .ok success

/-- A family of maps into a finite target, each as the list of its images. -/
def jointlySurjective (target : Nat) (family : List (List Nat)) : Bool :=
  (List.range target).all fun y => family.any (·.contains y)

/-- `[GM-ALG-050]`. -/
@[gaimua_req "GM-ALG-050"]
def certifySurjectivity (target : Nat) (family : List (List Nat)) (basis : String) : J Unit := do
  req (basis == "every_point") "F-ETC-POINTWISE-AS-JOINT" "basis"
    s!"joint surjectivity is certified at every point of the target, not by {basis}"
  req (jointlySurjective target family) "F-ETC-POINTWISE-AS-JOINT" "family"
    s!"point {((List.range target).find? fun y => !family.any (·.contains y)).getD 0} is covered by no member"

@[gaimua_req "GM-ALG-050"]
theorem jointlySurjective_sound {t : Nat} {fam : List (List Nat)} (h : jointlySurjective t fam = true) :
    ∀ y < t, ∃ f ∈ fam, y ∈ f := by
  intro y hy
  have := List.all_eq_true.mp h y (List.mem_range.mpr hy)
  obtain ⟨f, hf, hc⟩ := List.any_eq_true.mp this
  exact ⟨f, hf, List.contains_iff_mem.mp hc⟩

/-- `[GM-ALG-054]`. -/
@[gaimua_req "GM-ALG-054"]
def summary (obligations : List (String × Option String)) (readAs : String) : J (List String) := do
  req (obligations.all (·.2.isNone)) "F-ETC-AUTHORITY-IN-OBLIGATION" "obligations"
    "an obligation of the action-groupoid summary carries no authority reference"
  req (readAs == "obligations") "F-ETC-SUMMARY-AS-THEOREM" "reading"
    s!"the summary establishes no {readAs}; it emits obligations"
  pure (obligations.map (·.1))

/-! ## Links, the literal theory, gluing, candidate bundles, grounding -/

/-- `[GM-ALG-093]`: a refused link returns its forbidden-collapse receipt; endpoints are no comparison. -/
@[gaimua_req "GM-ALG-093"]
def link (allowed : Bool) (evidence : String) (reportedAs : String) : J String := do
  req (!(evidence == "endpoints" && reportedAs == "comparison")) "F-HAP-ENDPOINTS-AS-COMPARISON" "evidence"
    "an endpoint check does not establish a comparison"
  pure (if allowed then "AllowedTransport" else "ForbiddenCollapseReceipt")

/-- `[GM-ALG-094]`: the literal-theory contract returns conditional obligations and a non-promotion record. -/
@[gaimua_req "GM-ALG-094"]
def literalTheory (obligations : List String) (derive : Option String) : J (List String × String) :=
  match derive with
  | some c => refuse "F-HAP-LITERAL-CONSEQUENCE" "consequence"
      s!"no consequence ({c}) is derived from the literal-theory output; the non-promotion record stands"
  | none => .ok (obligations.map (s!"conditional: " ++ ·), "non-promotion: no truth verdict; no path to E")

/-- `[GM-ALG-103]`. -/
@[gaimua_req "GM-ALG-103"]
def glue (overlapContract effectivity : Option String) (method : String) : J String := do
  req (overlapContract.isSome && effectivity.isSome) "F-ENG-CONCATENATION-AS-GLUING" "contract"
    "a glued result rests on the declared overlap contract and effectivity profile"
  req (!["concatenation", "policy_merge"].contains method) "F-ENG-CONCATENATION-AS-GLUING" "method"
    s!"a {method} is not gluing"
  pure "GluedResult"

structure Claim where
  kind : String
  premises : List String
  conclusion : String
  deriving DecidableEq, Repr

/-- `[GM-ALG-144]`: a countermodel refutes only the exact claim it matches; an empty search is no evidence. -/
@[gaimua_req "GM-ALG-144"]
def countermodel (claim : Claim) (cm : Option Claim) (readAs : String) : J String :=
  match cm with
  | none => if readAs == "support" then
      refuse "F-ENG-COUNTERMODEL-OVERREAD" "search" "a countermodel search that found nothing is not evidence for the claim"
    else .ok "no countermodel found within the search"
  | some c => if c == claim then .ok "refuted" else
      refuse "F-ENG-COUNTERMODEL-OVERREAD" "countermodel"
        s!"the countermodel matches the {c.kind} claim, not the {claim.kind} claim it is applied to"

/-- `[GM-ALG-112]`: grounding returns the unresolved symbols; a placeholder denotation is refused. -/
@[gaimua_req "GM-ALG-112"]
def ground (symbols : List String) (interpretation : List (String × String)) : J (List String) := do
  req (!interpretation.any (·.2 == "placeholder")) "F-LNG-PLACEHOLDER-SEMANTICS" "denotation"
    "a placeholder denotation is not accepted; the symbol is returned unresolved"
  pure (symbols.filter fun s => (interpretation.lookup s).isNone)

end GaiMua.Contracts.Review
