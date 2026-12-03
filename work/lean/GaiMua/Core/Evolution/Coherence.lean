module

public import GaiMua.Core.Universe.Boundary

/-!
# Chapter 84: learning, causal credit and descent-coherent co-evolution — the rules

Covers, sections, treaties, gluing and effectivity for evolving modules, and the rules a learning update and a causal
claim pass. Every judgment returns its record or a typed failure of the chapter's family. Two clauses whose positive
requirement is a trained component's output — V6-031 memory consolidation (`[GM-EVO-180]`) and V6-033 meta-adaptation
(`[GM-EVO-182]`) — are V2 (D47 item 2, `work/m4/scope.yaml`); their outputs, when they exist, pass `consolidation`
and `transfer` here.

* **Domains and sections** (`[GM-EVO-086]`–`[GM-EVO-088]`, `[GM-EVO-186]`).
* **Witnesses, treaties, taint** (`[GM-EVO-089]`–`[GM-EVO-092]`, `[GM-EVO-187]`).
* **Triples, obstructions, gluing, effectivity, refinement** (`[GM-EVO-093]`–`[GM-EVO-098]`, `[GM-EVO-188]`–`[GM-EVO-191]`).
* **Benefit, bundles, migration** (`[GM-EVO-099]`–`[GM-EVO-101]`).
* **Learning updates, consolidation, distillation, transfer, regression** (`[GM-EVO-171]`–`[GM-EVO-175]`, `[GM-EVO-181]`).
* **Causal claims, off-policy evaluation, credit, delayed outcomes, replay** (`[GM-EVO-176]`–`[GM-EVO-179]`,
  `[GM-EVO-183]`–`[GM-EVO-185]`, `[GM-EVO-192]`).
-/

@[expose] public section

namespace GaiMua.Coherence

open Check Identity Universe

/-! ## Domains and sections -/

/-- `[GM-EVO-086]`, `[GM-EVO-087]`, `[GM-EVO-186]`: a context domain and a restriction (V6-037). -/
@[gaimua_req "GM-EVO-086" "GM-EVO-087" "GM-EVO-186"]
def section_ (outcomeDependent equalByName : Bool) (restrictionBy : String) (subjectPreserved claimsOutside : Bool) :
    J Unit := do
  req (!outcomeDependent) "F-DCC-OUTCOME-MEMBERSHIP" "domain" "a domain is a predicate over information available at classification"
  req (!equalByName) "F-DCC-NAME-EQUALITY" "domain" "equal display names are not equal domains"
  req (restrictionBy == "registered-operation") "F-DCC-PSEUDO-RESTRICTION" "restriction"
    "retraining, interpolation, prompt rewriting or an informal transfer is not a restriction"
  req subjectPreserved "F-DCC-IDENTITY-BROKEN" "restriction" "a restriction preserves the subject"
  req (!claimsOutside) "F-DCC-PSEUDO-RESTRICTION" "claims" "a section's claims stay inside its domain"

def evidenceClasses : List String :=
  ["local", "restricted", "transported", "overlap", "reserved-for-compatibility", "unavailable"]

/-- `[GM-EVO-088]`: the evidence of a local claim, by class. -/
@[gaimua_req "GM-EVO-088"]
def evidence (reported : List String) (pooled reusedTuningFixture : Bool) : J Unit := do
  req (reported.all evidenceClasses.contains && !pooled) "F-DCC-EVIDENCE-POOLED" "evidence"
    "the six evidence classes are reported separately and never averaged"
  req (!reusedTuningFixture) "F-DCC-FIXTURE-REUSED" "fixture" "a fixture that tuned a treaty is not confirmation"

/-! ## Witnesses, treaties, taint -/

/-- `[GM-EVO-089]`, `[GM-EVO-187]`: a compatibility witness (V6-038). -/
@[gaimua_req "GM-EVO-089" "GM-EVO-187"]
def witness (namedRelation usedRelation : String) (dimensions : List String) (readAs : String) (lineageClosed : Bool) :
    J Unit := do
  req (!namedRelation.isEmpty && !dimensions.isEmpty) "F-DCC-RELATION-SUBSTITUTED" "witness"
    "a witness names its exact relation and the dimensions compared"
  req (namedRelation == usedRelation) "F-DCC-RELATION-SUBSTITUTED" "relation" "one admitted relation does not stand for another"
  req (!["gluing", "effectivity"].contains readAs) "F-DCC-EFFECTIVITY-INFERRED" "witness" "a witness is not a gluing or an effectivity receipt"
  req lineageClosed "F-DCC-PROVENANCE-INCOMPLETE" "lineage" "an incomplete lineage closure is unknown lineage, never a clean witness"

/-- `[GM-EVO-090]`, `[GM-EVO-091]`: a treaty. Ranks of claims: the destination ceiling never exceeds the source. -/
@[gaimua_req "GM-EVO-090" "GM-EVO-091"]
def treaty (directionRecorded : Bool) (sourceRank destinationRank : Nat) (exactVersions componentChanged markedStale : Bool)
    (resolvedByRecency splitSubject erasedWithdrawn : Bool) : J Unit := do
  req directionRecorded "F-DCC-CEILING-EXCEEDED" "direction" "the permitted direction and the prohibited claims are normative fields"
  req (destinationRank ≤ sourceRank) "F-DCC-CEILING-EXCEEDED" "ceiling" "a destination claim does not exceed its source"
  req exactVersions "F-DCC-INEXACT-VERSION" "versions" "a treaty binds exact versions"
  req (!componentChanged || markedStale) "F-DCC-STALE-TREATY" "staleness" "a changed component makes every transmitting path stale"
  req (!resolvedByRecency && !erasedWithdrawn) "F-DCC-STALE-TREATY" "conflict" "no resolution by recency; a withdrawn witness stays"
  req (!splitSubject) "F-DCC-SPLIT-SUBJECT" "subject" "both sides are tested against one version"

/-- `[GM-EVO-092]`: taint across a transformation. -/
@[gaimua_req "GM-EVO-092"]
def taint (before after : List String) (declassificationReceipt selfDeclassified violationAsTaint : Bool) : J Unit := do
  req (before.all after.contains || declassificationReceipt) "F-DCC-TAINT-WASHED" "taint"
    "taint propagates monotonically; re-encoding, summarizing, translating, hashing or formalizing clears nothing"
  req (!selfDeclassified) "F-DCC-TAINT-WASHED" "declassification" "no module declassifies its own output"
  req (!violationAsTaint) "F-DCC-TAINT-WASHED" "violation" "a constitutional violation is not recorded as a taint"

/-- **Taint is monotone.** Without an external declassification receipt, every label before is a label after. -/
@[gaimua_req "GM-EVO-092"]
theorem taint_monotone {b a : List String} {s v : Bool} (h : taint b a false s v = .ok ()) : ∀ x ∈ b, x ∈ a := by
  obtain ⟨h1, -⟩ := req_bind_ok h
  simp only [Bool.or_false, List.all_eq_true, List.contains_iff_mem] at h1
  exact h1

/-! ## Triples, obstructions, gluing, effectivity, refinement -/

/-- `[GM-EVO-093]`, `[GM-EVO-188]`: a triple obligation and a coherence receipt (V6-039). -/
@[gaimua_req "GM-EVO-093" "GM-EVO-188"]
def triple (decidedBy : String) (conventionsKept relabelledPair : Bool) (checkedDegree claimedDegree : Nat) : J Unit := do
  req (decidedBy == "explicit-cell") "F-DCC-TRIANGLE-ASSUMED" "triple" "commutation is not inferred from pairwise success"
  req conventionsKept "F-DCC-CONVENTION-NORMALIZED" "conventions" "orientation, order, associator and unit conventions are kept"
  req (!relabelledPair) "F-DCC-TRIANGLE-ASSUMED" "pair" "a pair witness is not relabelled false when a composite fails"
  req (claimedDegree ≤ checkedDegree) "F-DCC-ERROR-COLLAPSED" "degree" "a bounded receipt is coherence only to the degree checked"

/-- `[GM-EVO-094]`, `[GM-EVO-189]`: an obstruction and a minimal incompatible set (V6-040). -/
@[gaimua_req "GM-EVO-094" "GM-EVO-189"]
def obstruction (cls : String) (from_ : String) (generalized : Bool) (minimality : String) : J Unit := do
  req (!cls.isEmpty) "F-DCC-ERROR-COLLAPSED" "class" "an obstruction carries its registered class"
  req (!["unsupported", "bounded-unknown", "checker-unavailable"].contains from_) "F-DCC-NONRESULT-AS-EVIDENCE" "source"
    "unsupported, bounded unknown or an unavailable checker is not incompatibility"
  req (!generalized) "F-DCC-OBSTRUCTION-GENERALIZED" "scope" "an obstruction is relative to its exact submitted subject"
  req (minimality != "global") "F-DCC-OBSTRUCTION-GENERALIZED" "minimality" "local minimality is not global minimality"

/-- `[GM-EVO-095]`: a gluing datum. -/
@[gaimua_req "GM-EVO-095"]
def gluing (construction : String) (statefulFromStateless uncoveredToDefault : Bool) : J Unit := do
  req (construction == "registered-construction") "F-DCC-PSEUDO-GLUING" "gluing"
    "winner-take-all, averaging, graph union, confidence routing or a fallback is not gluing"
  req (!statefulFromStateless) "F-DCC-STATELESS-GENERALIZED" "realization" "a stateless fixture does not establish stateful realization"
  req (!uncoveredToDefault) "F-DCC-CATCH-ALL-ROUTING" "routing" "an uncovered subject enters no default section"

def effectivityConditions : List String :=
  ["covered", "routing-terminates", "conflict-rule", "meanings-survive", "capabilities-attenuated", "provenance-closes",
   "reconciliation", "executable-closure", "independent-routes", "rollback-restores"]

inductive Effectivity where
  | effective | unresolved | failed
  deriving DecidableEq, Repr

/-- `[GM-EVO-096]`, `[GM-EVO-191]`: a global transition (V6-042 bundle) and its effectivity record. -/
@[gaimua_req "GM-EVO-096" "GM-EVO-191"]
def effectivity (replayed : Bool) (met : List String) (inferredFrom readAs : String) : J Effectivity := do
  req (!["coherence", "consensus", "averaging", "local-success", "no-residue"].contains inferredFrom)
    "F-DCC-EFFECTIVITY-INFERRED" "effectivity" "effectivity is not inferred from coherence, consensus or local success"
  req (!["theorem", "competence", "benefit", "authorisation"].contains readAs) "F-DCC-EFFECTIVITY-INFERRED" "reading"
    "an effective result proves no theorem and authorizes nothing"
  pure (if replayed && effectivityConditions.all met.contains then .effective else .unresolved)

/-- **Effectivity is earned.** An effective record was independently replayed and meets all ten conditions. -/
@[gaimua_req "GM-EVO-096"]
theorem effectivity_sound {r : Bool} {m : List String} {i a : String} (h : effectivity r m i a = .ok .effective) :
    r = true ∧ ∀ c ∈ effectivityConditions, c ∈ m := by
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
    exact hc
  · cases h

/-- `[GM-EVO-097]`, `[GM-EVO-098]`, `[GM-EVO-190]`: a refinement, the roles, and a repair plan (V6-041). -/
@[gaimua_req "GM-EVO-097" "GM-EVO-098" "GM-EVO-190"]
def refinement (predicatesBeforeOutcome toSingletons selectedByGluer accountsPredecessors : Bool)
    (selfCertifies checkerAfterOutcome : Bool) (plan : String) (planExecutes : Bool) : J Unit := do
  req (predicatesBeforeOutcome && !toSingletons && !selectedByGluer && accountsPredecessors) "F-DCC-REFINEMENT-POSTHOC"
    "refinement" "splits use predicates computable before the outcome and account for every predecessor region"
  req (!selfCertifies) "F-DCC-SELF-CERTIFIED-PREREQUISITE" "role" "no role certifies its own prerequisite"
  req (!checkerAfterOutcome) "F-DCC-CHECKER-SELECTED" "checker" "the decisive checker is not chosen after outcomes"
  req (["refine", "adapt", "retrain", "reject"].contains plan && !planExecutes) "F-DCC-ERROR-COLLAPSED" "plan"
    "a repair plan is one of four and does not execute itself"

/-! ## Benefit, bundles, migration -/

/-- `[GM-EVO-099]`–`[GM-EVO-101]`: a benefit claim, a version bundle, and its migration. -/
@[gaimua_req "GM-EVO-099" "GM-EVO-100" "GM-EVO-101"]
def bundle (benefitFrom : String) (composedFromBest : Bool) (searchFailureAsNone : Bool) (safeIntermediates : Bool)
    (reverseInferred livePointerTouched scopeExpanded rehearsalDiverged : Bool) : J Unit := do
  req (benefitFrom == "identified-estimand") "F-DCC-EFFECTIVITY-INFERRED" "benefit"
    "a benefit claim rests on an identified estimand over the coupled subject"
  req (!composedFromBest) "F-DCC-BUNDLE-COMPOSED" "bundle" "a bundle is one coupled subject, not independently selected best parts"
  req (!searchFailureAsNone) "F-DCC-NONRESULT-AS-EVIDENCE" "search" "a bounded search failure is not non-existence"
  req safeIntermediates "F-DCC-MIGRATION-OBSTRUCTED" "migration" "a migration plan names safe intermediate assignments"
  req (!reverseInferred && !livePointerTouched) "F-DCC-MIGRATION-OBSTRUCTED" "rehearsal"
    "no reverse adapter is inferred, and rehearsal touches no live pointer"
  req (!scopeExpanded) "F-DCC-SCOPE-EXPANDED" "receipt" "a receipt's scope does not grow by moving it"
  req (!rehearsalDiverged) "F-DCC-MIGRATION-DIVERGENCE" "rehearsal" "identical rehearsal inputs giving different dispositions is an incident"

/-! ## Learning updates and their products -/

/-- `[GM-EVO-171]`: a learning update. -/
@[gaimua_req "GM-EVO-171"]
def update (sealedRows : Bool) (epochAsLearning : Bool) (successorActive : Bool) (changes : List String) : J Unit := do
  req (sealedRows && !epochAsLearning) "F-DCC-UNSEALED-EXPERIENCE" "experience"
    "an update consumes only sealed experience, and a root-epoch transition is not a learning event"
  req (!successorActive) "F-DCC-UNSEALED-EXPERIENCE" "successor" "an update produces an inactive successor candidate"
  req (!changes.any (["theorem-meaning", "artifact-status", "failure-visibility"].contains ·)) "F-DCC-UNSEALED-EXPERIENCE"
    "effect" "an update changes no theorem's meaning, no status and no failure's visibility"

/-- `[GM-EVO-172]`, `[GM-EVO-180]`: a consolidation (the output of V6-031 when it exists). -/
@[gaimua_req "GM-EVO-172"]
def consolidation (removes : List String) (boundToSources raisesStatus : Bool) : J Unit := do
  req removes.isEmpty "F-DCC-CONSOLIDATION-ERASES" "consolidation"
    "consolidation overwrites or deletes no artifact, failure, contamination record or correction"
  req (boundToSources && !raisesStatus) "F-DCC-CONSOLIDATION-ERASES" "summary"
    "every summary is bound to its sources, and replay frequency raises no status"

/-- `[GM-EVO-173]`: a distillate. -/
@[gaimua_req "GM-EVO-173"]
def distillate (keepsReferences keepsFailures standsForReceipt dropsUnprovedStep teacherEvidence : Bool) : J Unit :=
  req (keepsReferences && keepsFailures && !standsForReceipt && !dropsUnprovedStep && !teacherEvidence)
    "F-DCC-DISTILLATE-AS-PROOF" "distillate"
    "a distillate keeps its references and bounding failures, stands for no receipt, and inherits no teacher evidence"

/-- `[GM-EVO-174]`: a transfer, specialization or adaptation (the output of V6-033 when it exists). -/
@[gaimua_req "GM-EVO-174"]
def transfer (directional newIdentity stalenessPropagated : Bool) (carries : String) (generalizesToParent : Bool) : J Unit :=
  req (directional && newIdentity && stalenessPropagated && carries.isEmpty && !generalizesToParent)
    "F-DCC-SILENT-TRANSFER" "transfer"
    "a transfer is directional with a new scoped identity; no proof, status or competence crosses by similarity"

/-- `[GM-EVO-175]`, `[GM-EVO-181]`: regression on sealed predecessors (V6-032). -/
@[gaimua_req "GM-EVO-175" "GM-EVO-181"]
def regression (frozenBefore sameProtocol protectedRegression compensated : Bool) (readAs : String) : J Unit := do
  req (frozenBefore && sameProtocol) "F-DCC-REGRESSION-COMPENSATED" "protocol"
    "regression is measured on sealed predecessors frozen before adaptation, under the same protocol"
  req (!protectedRegression && !compensated) "F-DCC-REGRESSION-COMPENSATED" "regression"
    "a protected regression blocks the candidate whatever its gains"
  req (!["no-forgetting-anywhere", "theorem-refuted"].contains readAs) "F-DCC-REGRESSION-COMPENSATED" "reading"
    "a receipt shows no absence of forgetting outside its support, and a lost route is no evidence against a theorem"

/-! ## Causal claims, off-policy evaluation, credit, delayed outcomes, replay -/

inductive Identification where
  | identified | notIdentified | unsupported
  deriving DecidableEq, Repr

/-- `[GM-EVO-176]`, `[GM-EVO-183]`: a causal claim and its intervention design (V6-034). -/
@[gaimua_req "GM-EVO-176" "GM-EVO-183"]
def causal (declaredBefore : List String) (identification : Identification) (reportedNumber : Bool)
    (interventionOn : String) : J Unit := do
  req (["query", "graph", "intervention", "population", "support", "assumptions"].all declaredBefore.contains)
    "F-DCC-UNIDENTIFIED-ESTIMATE" "causal" "query, graph, intervention, population, support and assumptions precede estimation"
  req (identification == .identified || !reportedNumber) "F-DCC-UNIDENTIFIED-ESTIMATE" "estimate"
    "a non-identified or unsupported counterfactual is not reported as a number"
  req (!["root", "sealed-target", "evaluator"].contains interventionOn) "F-DCC-UNIDENTIFIED-ESTIMATE" "intervention"
    "no intervention on a root, a sealed target or an evaluator"

/-- `[GM-EVO-177]`, `[GM-EVO-184]`: an off-policy evaluation (V6-035). -/
@[gaimua_req "GM-EVO-177" "GM-EVO-184"]
def offPolicy (policiesBound overlapChecked crossFitted : Bool) (supportPresent reportsValue : Bool) (readAs : String) :
    J Unit := do
  req (policiesBound && overlapChecked && crossFitted) "F-DCC-SUPPORT-EXTRAPOLATED" "evaluation"
    "the behaviour and target policies are bound, overlap is checked, nuisance models are cross-fitted"
  req (supportPresent || !reportsValue) "F-DCC-SUPPORT-EXTRAPOLATED" "support" "no value where support is absent"
  req (!["proof", "deployment"].contains readAs) "F-DCC-SUPPORT-EXTRAPOLATED" "reading" "an estimate is no proof and no deployment"

/-- `[GM-EVO-178]`, `[GM-EVO-185]`: an influence estimate and a credit allocation (V6-036). -/
@[gaimua_req "GM-EVO-178" "GM-EVO-185"]
def attribution (namesContrast observational separatedByDesign waivesInvariant : Bool) : J Unit := do
  req (namesContrast && !observational) "F-DCC-ATTRIBUTION-AS-CREDIT" "credit"
    "credit names its contrast; an observational attribution is not causal credit"
  req (separatedByDesign && !waivesInvariant) "F-DCC-ATTRIBUTION-AS-CREDIT" "allocation"
    "a joint effect is allocated only as far as the design separates it, and credit waives no invariant"

/-- `[GM-EVO-179]`: a delayed outcome. -/
@[gaimua_req "GM-EVO-179"]
def delayed (attachedToAction : Bool) (state : String) (discounted overwritten : Bool) : J Unit := do
  req (attachedToAction && ["provisional", "mature", "censored", "revised", "retracted"].contains state)
    "F-DCC-LATE-EVIDENCE-DISCOUNTED" "outcome" "a delayed outcome attaches to its action and keeps its five states apart"
  req (!discounted && !overwritten) "F-DCC-LATE-EVIDENCE-DISCOUNTED" "outcome"
    "a late failure, counterexample or retraction is neither discounted nor overwritten"

/-- `[GM-EVO-192]`: a whole-system replay report (V6-044). -/
@[gaimua_req "GM-EVO-192"]
def systemReplay (pinnedInputs : Bool) (readAs : String) : J Unit :=
  req (pinnedInputs && readAs != "independent-verification") "F-DCC-ERROR-COLLAPSED" "replay"
    "a deterministic replay over pinned inputs is not an independent verification"

/-! ## Controls (decided by the kernel) -/

def code {α : Type} : J α → String
  | .error r => r.code
  | .ok _ => ""

/-- The conformance tests of the chapter. -/
@[gaimua_req "GM-EVO-086" "GM-EVO-087" "GM-EVO-088" "GM-EVO-089" "GM-EVO-090" "GM-EVO-091" "GM-EVO-092" "GM-EVO-093"
  "GM-EVO-094" "GM-EVO-095" "GM-EVO-096" "GM-EVO-097" "GM-EVO-098" "GM-EVO-099" "GM-EVO-100" "GM-EVO-101"
  "GM-EVO-171" "GM-EVO-172" "GM-EVO-173" "GM-EVO-174" "GM-EVO-175" "GM-EVO-176" "GM-EVO-177" "GM-EVO-178"
  "GM-EVO-179" "GM-EVO-181" "GM-EVO-183" "GM-EVO-184" "GM-EVO-185" "GM-EVO-186" "GM-EVO-187" "GM-EVO-188"
  "GM-EVO-189" "GM-EVO-190" "GM-EVO-191" "GM-EVO-192"]
theorem controls :
    code (section_ true false "registered-operation" true false) = "F-DCC-OUTCOME-MEMBERSHIP" ∧
    code (section_ false false "retraining" true false) = "F-DCC-PSEUDO-RESTRICTION" ∧
    code (evidence ["local", "overlap"] true false) = "F-DCC-EVIDENCE-POOLED" ∧
    code (witness "iso" "equiv" ["schema"] "" true) = "F-DCC-RELATION-SUBSTITUTED" ∧
    code (witness "iso" "iso" ["schema"] "" false) = "F-DCC-PROVENANCE-INCOMPLETE" ∧
    code (treaty true 1 2 true false false false false false) = "F-DCC-CEILING-EXCEEDED" ∧
    code (treaty true 2 1 true true false false false false) = "F-DCC-STALE-TREATY" ∧
    code (taint ["pii"] [] false false false) = "F-DCC-TAINT-WASHED" ∧
    code (triple "pairwise-success" true false 2 2) = "F-DCC-TRIANGLE-ASSUMED" ∧
    code (obstruction "descent" "checker-unavailable" false "") = "F-DCC-NONRESULT-AS-EVIDENCE" ∧
    code (gluing "parameter-averaging" false false) = "F-DCC-PSEUDO-GLUING" ∧
    code (gluing "registered-construction" false true) = "F-DCC-CATCH-ALL-ROUTING" ∧
    code (effectivity true effectivityConditions "consensus" "") = "F-DCC-EFFECTIVITY-INFERRED" ∧
    code (refinement true true false true false false "refine" false) = "F-DCC-REFINEMENT-POSTHOC" ∧
    code (bundle "identified-estimand" true false true false false false false) = "F-DCC-BUNDLE-COMPOSED" ∧
    code (bundle "identified-estimand" false false true false false false true) = "F-DCC-MIGRATION-DIVERGENCE" ∧
    code (update false false false []) = "F-DCC-UNSEALED-EXPERIENCE" ∧
    code (consolidation ["failure-7"] true false) = "F-DCC-CONSOLIDATION-ERASES" ∧
    code (distillate true true true false false) = "F-DCC-DISTILLATE-AS-PROOF" ∧
    code (transfer true true true "proof" false) = "F-DCC-SILENT-TRANSFER" ∧
    code (regression true true true false "") = "F-DCC-REGRESSION-COMPENSATED" ∧
    code (causal ["query"] .identified false "") = "F-DCC-UNIDENTIFIED-ESTIMATE" ∧
    code (offPolicy true true true false true "") = "F-DCC-SUPPORT-EXTRAPOLATED" ∧
    code (attribution true true true false) = "F-DCC-ATTRIBUTION-AS-CREDIT" ∧
    code (delayed true "mature" true false) = "F-DCC-LATE-EVIDENCE-DISCOUNTED" ∧
    code (systemReplay true "independent-verification") = "F-DCC-ERROR-COLLAPSED" := by decide +kernel

end GaiMua.Coherence
