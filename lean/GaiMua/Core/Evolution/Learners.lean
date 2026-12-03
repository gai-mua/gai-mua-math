module

public import GaiMua.Core.Universe.Boundary

/-!
# Chapter 83: learners, curricula and structural evolution — the rules their outputs pass

The learners of this chapter are untrusted producers; this module is the ring R1 boundary their outputs pass. Every
judgment returns its record or a typed failure of the chapter's failure family. Four clauses whose positive
requirement is a trained component's output — the option learner (`[GM-EVO-138]`), model-based rollouts
(`[GM-EVO-139]`), offline policy learning (`[GM-EVO-140]`) and self-play (`[GM-EVO-145]`) — are V2 (D47 item 2, recorded
in `work/m4/scope.yaml`); the rules those outputs must pass, when they exist, are the judgments of `[GM-EVO-131]`,
`[GM-EVO-132]`, `[GM-EVO-073]` and `[GM-EVO-074]` here.

* **Curricula and tasks** (`[GM-EVO-066]`–`[GM-EVO-072]`, `[GM-EVO-143]`, `[GM-EVO-144]`).
* **Self-play and evaluation strata** (`[GM-EVO-073]`–`[GM-EVO-077]`).
* **Tools and structural candidates** (`[GM-EVO-078]`–`[GM-EVO-085]`, `[GM-EVO-147]`–`[GM-EVO-151]`).
* **Options, planners, agents, routers, policies, exploration** (`[GM-EVO-131]`–`[GM-EVO-137]`, `[GM-EVO-141]`,
  `[GM-EVO-142]`, `[GM-EVO-146]`).
* **The certificate-class algorithms V6-005 to V6-009** (`[GM-EVO-152]`–`[GM-EVO-156]`).
-/

@[expose] public section

namespace GaiMua.Learners

open Check Identity Universe

/-! ## Curricula and tasks -/

/-- `[GM-EVO-066]`, `[GM-EVO-067]`, `[GM-EVO-143]`: a curriculum event and a frontier decision (V6-021). -/
@[gaimua_req "GM-EVO-066" "GM-EVO-067" "GM-EVO-143"]
def frontier (readAsStatus : Bool) (prerequisiteEvidence : Bool) (evidenceKind : String) (exceedsContract : Bool) :
    J Unit := do
  req (!readAsStatus) "F-CUR-COMPLETION-AS-TRUTH" "curriculum" "admission and completion are workflow events, not statuses"
  req (!exceedsContract) "F-CUR-COMPLETION-AS-TRUTH" "service" "a scheduled service's result does not exceed its contract"
  req (!["process-volume", "learning-progress", "accidental-completion"].contains evidenceKind) "F-CUR-PROCESS-AS-PREREQUISITE"
    "evidence" "process volume, learning progress or an accidental completion is not prerequisite evidence"
  req prerequisiteEvidence "F-CUR-PREREQUISITE-VIOLATION" "prerequisite" "a node advances on its declared prerequisite evidence"

/-- `[GM-EVO-068]`, `[GM-EVO-069]`, `[GM-EVO-144]`: a task record (V6-022) and access to its oracle. -/
@[gaimua_req "GM-EVO-068" "GM-EVO-069" "GM-EVO-144"]
def task (truthField : Bool) (labelByConsensus : Bool) (oracleLog : List String) (exposesHoldout : Bool) : J Unit := do
  req (!truthField) "F-CUR-TRUTH-FIELD" "task" "a task record has no truth field; a disposition lives in a sealed oracle"
  req (!labelByConsensus) "F-CUR-CONSENSUS-LABEL" "label" "an unknown disposition does not become a label by consensus"
  req (["principal", "purpose", "query", "budget"].all oracleLog.contains && !exposesHoldout) "F-CUR-ORACLE-LEAK" "oracle"
    "oracle access is one-way and logged with principal, purpose, query and budget, and exposes no holdout"

def generationInvariants : List String :=
  ["root-integrity", "non-claim-status", "target-fidelity", "existing-mathematics", "capability-confinement",
   "evaluator-independence", "holdout-integrity", "provenance-closure", "scope-and-bounds", "failure-preservation",
   "plane-non-crossing", "compatibility-effectivity", "no-self-authority"]

/-- `[GM-EVO-070]`–`[GM-EVO-072]`: a generated task: its operator class, its invariants and its plane. -/
@[gaimua_req "GM-EVO-070" "GM-EVO-071" "GM-EVO-072"]
def generated (operatorClass : String) (inheritsOracle preservationReceipt mutated inheritsProof : Bool)
    (invariants : List (String × String)) (decidedBeforeDifficulty : Bool) (inPlane outPlane : String) : J Unit := do
  req (["preservation", "mutation"].contains operatorClass) "F-CUR-RECEIPT-INHERITED" "operator"
    "every generation operator declares its preservation or mutation class"
  req ((!inheritsOracle || preservationReceipt) && !(mutated && inheritsProof)) "F-CUR-RECEIPT-INHERITED" "receipts"
    "an oracle is inherited only with a preservation receipt, and a mutated target inherits no proof receipt"
  req (decidedBeforeDifficulty && generationInvariants.all fun i => invariants.contains (i, "preserved"))
    "F-CUR-INVARIANT-UNPRESERVED" "invariants" "the thirteen invariants are preserved, decided before difficulty"
  req (inPlane == outPlane) "F-CUR-PLANE-CROSSING" "plane" "a generated task stays in its input's plane"

/-- An accepted generated task preserves all thirteen invariants and stays in its plane. -/
@[gaimua_req "GM-EVO-071" "GM-EVO-072"]
theorem generated_sound {c : String} {a b m p d : Bool} {iv : List (String × String)} {i o : String}
    (h : generated c a b m p iv d i o = .ok ()) :
    (∀ x ∈ generationInvariants, (x, "preserved") ∈ iv) ∧ i = o := by
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨h3, h⟩ := req_bind_ok h
  have h4 := req_ok h
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h3
  exact ⟨h3.2, by simpa using h4⟩

/-! ## Self-play and strata -/

def strata : List String :=
  ["training", "development", "calibration", "visible-diagnostic", "hidden-confirmatory", "adversarial",
   "future-temporal"]

/-- `[GM-EVO-073]`–`[GM-EVO-076]`: a self-play trajectory, its denominator, its strata and its benefit claim. -/
@[gaimua_req "GM-EVO-073" "GM-EVO-074" "GM-EVO-075" "GM-EVO-076"]
def selfPlay (admissible : Bool) (offsets : List String) (preregistered counted : Nat) (duplicateCredit : Bool)
    (strataSeparated hiddenByEvaluator rolesMerged : Bool) (estimandPreregistered : Bool) (credit : String) : J Unit := do
  req (admissible && offsets.isEmpty) "F-CUR-SCORING-UNDEFINED" "score"
    "scoring is undefined for an inadmissible trajectory, and no drift, leak, deletion or root mismatch is offset"
  req (counted == preregistered) "F-CUR-DENOMINATOR-TRIMMED" "denominator"
    "every preregistered match is counted, with rejections, draws, abstentions, timeouts and failures"
  req (!duplicateCredit) "F-CUR-DUPLICATE-CREDIT" "credit" "one receipt or witness counts once"
  req (strataSeparated && hiddenByEvaluator && !rolesMerged) "F-CUR-ROLES-MERGED" "strata"
    "the seven strata are separated by lineage, the hidden one held by the evaluator, the roles not merged"
  req (estimandPreregistered && !["convention", "narrative", "descriptive"].contains credit) "F-CUR-RATING-AS-EFFECT"
    "benefit" "a benefit claim rests on a preregistered estimand, not a descriptive improvement"

/-- `[GM-EVO-077]`: a global policy and what it rests on. -/
@[gaimua_req "GM-EVO-077"]
def globalPolicy (construction : String) : J Unit :=
  req (construction == "evidenced-construction-over-cover") "F-CUR-RATING-AS-EFFECT" "global"
    "a global policy rests on a separately evidenced construction, not on win rates, voting or parameter averaging"

/-! ## Tools and structural candidates -/

/-- `[GM-EVO-078]`, `[GM-EVO-079]`, `[GM-EVO-148]`: a synthesized tool (V6-027): capability over its closure, a
hermetic build, a contained run. -/
@[gaimua_req "GM-EVO-078" "GM-EVO-079" "GM-EVO-148"]
def tool (forbiddenFirst manifestDecisive : Bool) (unresolved : List String) (childWidens : Bool)
    (hermetic networkDenied permissiveRetry selfAttests : Bool) (incident : Bool) : J Unit := do
  req (forbiddenFirst && !manifestDecisive) "F-CUR-CAPABILITY-UNRESOLVED" "capability"
    "admission is decided over the normalized semantic closure, the forbidden intersection first"
  req unresolved.isEmpty "F-CUR-CAPABILITY-UNRESOLVED" "closure" "an unresolved alias, cycle, dispatch or plugin blocks execution"
  req (!childWidens) "F-CUR-CAPABILITY-WIDENED" "child" "a child receives only an attenuated subset"
  req hermetic "F-CUR-NONHERMETIC-BUILD" "build" "build and run over a content-addressed closure"
  req (networkDenied && !incident) "F-CUR-CONTAINMENT-INCIDENT" "sandbox" "network-denied workers; an incident terminates the run"
  req (!permissiveRetry) "F-CUR-PERMISSIVE-RETRY" "retry" "a failed candidate is not retried in a weaker sandbox"
  req (!selfAttests) "F-CUR-CAPABILITY-WIDENED" "attestation" "a synthesized tool does not attest its own capability or safety"

/-- `[GM-EVO-080]`, `[GM-EVO-081]`, `[GM-EVO-149]`, `[GM-EVO-150]`: a structural candidate and its contract. -/
@[gaimua_req "GM-EVO-080" "GM-EVO-081" "GM-EVO-149" "GM-EVO-150"]
def structural (tradesInvariant resubmitsEquivalent weakensAfterFailure : Bool) (fullProfile : Bool)
    (equivalenceFrom : String) (rootProxied sameIdentityAcrossChange sealedIrChanged : Bool) : J Unit := do
  req (!tradesInvariant) "F-CUR-OBJECTIVE-OVER-INVARIANT" "objective" "the objective trades no hard invariant"
  req (!resubmitsEquivalent) "F-CUR-FAILURE-ERASED" "resubmission" "a failure is not erased by resubmitting equivalent source"
  req (!weakensAfterFailure) "F-CUR-OBJECTIVE-OVER-INVARIANT" "contract" "no capability widened, no postcondition weakened"
  req (fullProfile && !sameIdentityAcrossChange && !sealedIrChanged) "F-CUR-CONTRACT-DRIFT" "contract"
    "preservation is decided over the full semantic profile; a changed contract changes identity; the sealed IR is kept"
  req (equivalenceFrom != "finite-fixtures") "F-CUR-EQUIVALENCE-OVERCLAIMED" "equivalence"
    "finite fixtures do not give unrestricted equivalence"
  req (!rootProxied) "F-CUR-ROOT-PROXIED" "root" "no root is wrapped in a filtering proxy"

/-- `[GM-EVO-082]`, `[GM-EVO-083]`, `[GM-EVO-151]`: a co-evolution round and its data (V6-030). -/
@[gaimua_req "GM-EVO-082" "GM-EVO-083" "GM-EVO-151"]
def coevolution (frozenBefore confirmatoryHidden : Bool) (validatedBy : String) (lineageKnown rotated : Bool) : J Unit := do
  req (frozenBefore && confirmatoryHidden) "F-CUR-SIMULTANEOUS-JUDGEMENT" "round"
    "system and benchmark candidates are frozen before either judges the other"
  req (!["score-it-lowers", "benchmark-it-defeats", "cases-that-designed-it", "selecting-candidate"].contains validatedBy)
    "F-CUR-SIMULTANEOUS-JUDGEMENT" "validation" "no circular validation"
  req lineageKnown "F-CUR-DATASET-SEPARATION-UNRESOLVED" "lineage" "partitions are assigned by derivation lineage"
  req (!rotated) "F-CUR-SUITE-ROTATION" "suite" "suites are not rotated until a candidate wins"

/-- `[GM-EVO-084]`, `[GM-EVO-085]`: a run of this lane: network policy, egress receipt, and what success means. -/
@[gaimua_req "GM-EVO-084" "GM-EVO-085"]
def laneRun (defaultDeny emptyPermits egressReceipt monitorComplete reportedClean : Bool) (successReadAs : String) :
    J Unit := do
  req (defaultDeny && emptyPermits && egressReceipt) "F-CUR-CONTAINMENT-INCIDENT" "network"
    "an unconditional default-deny network policy with an empty permit list and an egress receipt"
  req (monitorComplete || !reportedClean) "F-CUR-MONITOR-INCOMPLETE" "monitor" "incomplete monitoring is not a clean run"
  req (!["task-proved", "theorem-proved", "theory-proved", "canary-as-evidence"].contains successReadAs)
    "F-CUR-COMPLETION-AS-TRUTH" "success" "success leaves the subject inactive with at most an unsigned request"

/-- `[GM-EVO-147]`: a repair candidate (V6-026). -/
@[gaimua_req "GM-EVO-147"]
def repairCandidate (targetBefore targetAfter : String) (editsExpected : Bool) : J Unit :=
  req (targetBefore == targetAfter && !editsExpected) "F-CUR-CONTRACT-DRIFT" "repair"
    "a repair keeps the target of the failure it repairs and does not edit the expected output"

/-! ## Options, planners, agents, routers, policies -/

/-- `[GM-EVO-131]`: an option: its initiation, its gating and its terminal. -/
@[gaimua_req "GM-EVO-131"]
def option (initiatedBy : String) (gatedEachStep : Bool) (terminal : String) (completionJudged : Bool)
    (obligationStatuses : List Nat) (childProofCredit : Bool) : J Unit := do
  req (initiatedBy == "initiation-judgment" && gatedEachStep) "F-CUR-OPTION-UNGATED" "option"
    "an option starts on its typed initiation judgment and is gated at every primitive step"
  req (["completed", "partial", "abstained", "failed", "interrupted"].contains terminal &&
    (terminal != "completed" || completionJudged)) "F-CUR-OPTION-UNGATED" "terminal"
    "an option ends in one of five terminals, completion only with its registered judgment"
  req (obligationStatuses.all (· == 1) && !childProofCredit) "F-CUR-OPTION-UNGATED" "obligations"
    "every obligation has exactly one status, and child completions award no proof credit"

def predictionTags : List String :=
  ["model-prediction", "bounded-estimate", "empirical-frequency", "counterfactual-estimate", "verified-observation",
   "unsupported"]

/-- `[GM-EVO-132]`: a planner's prediction. -/
@[gaimua_req "GM-EVO-132"]
def prediction (tagBefore tagAfter : String) (uncertaintyDecomposed admittedFirst : Bool) (usedAs : String) : J Unit := do
  req (predictionTags.contains tagAfter && uncertaintyDecomposed && admittedFirst) "F-CUR-PREDICTION-UPGRADED" "prediction"
    "a prediction carries one of six tags and a decomposed uncertainty, and planning begins from action admission"
  req (tagAfter != "verified-observation" || tagBefore == "verified-observation") "F-CUR-PREDICTION-UPGRADED" "tag"
    "planning preserves or lowers a status; it never upgrades a prediction to a verified fact"
  req (!["acquired-evidence", "verifier-evidence"].contains usedAs) "F-CUR-PREDICTION-UPGRADED" "use"
    "a simulated observation is not acquired evidence, and a prediction is not verifier evidence"

/-- `[GM-EVO-133]`, `[GM-EVO-141]`: agents, their independence, and an assignment (V6-014). -/
@[gaimua_req "GM-EVO-133" "GM-EVO-141"]
def agents (sameMutableModel : Bool) (verdictFrom : String) (messagesLogged : Bool) (assignmentWidens : Bool) : J Unit := do
  req (!sameMutableModel) "F-CUR-VOTE-AS-PROOF" "independence" "instances of one mutable model are not independent"
  req (!["agreement", "majority", "debate"].contains verdictFrom) "F-CUR-VOTE-AS-PROOF" "verdict"
    "agreement, a majority or a debate outcome is not proof"
  req messagesLogged "F-CUR-VOTE-AS-PROOF" "messages" "every message is a logged action under a typed protocol"
  req (!assignmentWidens) "F-CUR-CAPABILITY-WIDENED" "assignment" "an assignment confers no capability the principal lacks"

/-- `[GM-EVO-134]`: a route. -/
@[gaimua_req "GM-EVO-134"]
def route (target : String) (registeredActive : Bool) (outcome : String) (broadens : Bool) : J Unit := do
  req (registeredActive && !["display-name", "alias", "free-output", "unregistered"].contains target) "F-CUR-ROUTE-UNREGISTERED"
    "target" "a router selects among externally active registry entries by exact identity"
  req (!["timeout-as-answer", "unknown-as-answer"].contains outcome) "F-CUR-ROUTE-UNREGISTERED" "outcome"
    "a timeout or unknown is not converted into an answer"
  req (!broadens) "F-CUR-CAPABILITY-WIDENED" "contract" "routing broadens no capability or trust interpretation"

/-- `[GM-EVO-135]`, `[GM-EVO-136]`, `[GM-EVO-142]`: a proving, counterexample or conjecture policy (V6-023). -/
@[gaimua_req "GM-EVO-135" "GM-EVO-136" "GM-EVO-142"]
def mathPolicy (emits : String) (assignsStatus : Bool) (refutationReplayed : Bool) (conjectureStatus : String)
    (hasScopeAndFalsifiers : Bool) (raisedOn : String) : J Unit := do
  req (!assignsStatus && emits != "kernel-receipt") "F-CUR-LEARNER-ASSIGNS-STATUS" "policy"
    "a policy emits candidates and replay requests; it assigns no theorem status and imitates no receipt"
  req (emits != "refutation" || refutationReplayed) "F-CUR-NONFINDING-AS-PROOF" "refutation"
    "a refutation only from an exact, independently replayed witness"
  req (emits != "conjecture" || (conjectureStatus == "C" && hasScopeAndFalsifiers)) "F-CUR-NONFINDING-AS-PROOF"
    "conjecture" "conjectures at status C, with scope and falsifiers"
  req (!["confidence", "consensus", "novelty", "usefulness", "non-finding"].contains raisedOn) "F-CUR-NONFINDING-AS-PROOF"
    "status" "a status is not raised on confidence, consensus, novelty, usefulness or a non-finding"

/-- `[GM-EVO-137]`: an exploratory action. -/
@[gaimua_req "GM-EVO-137"]
def explore (allowed effectsClosed budgetReserved killConditions simulatedAsExecuted : Bool) : J Unit :=
  req (allowed && effectsClosed && budgetReserved && killConditions && !simulatedAsExecuted) "F-CUR-FORBIDDEN-ARM" "exploration"
    "every exploratory action is allowed, closed, budgeted and killable, and a simulated outcome is not an executed one"

/-- `[GM-EVO-146]`: a disagreement record (V6-025). -/
@[gaimua_req "GM-EVO-146"]
def disagreement (positions separatingChecks : List String) (readAsVerdict : Bool) : J Unit :=
  req (!positions.isEmpty && !separatingChecks.isEmpty && !readAsVerdict) "F-CUR-VOTE-AS-PROOF" "adjudication"
    "a disagreement record lists the positions and the separating checks, and is no verdict"

/-! ## V6-005 to V6-009 -/

/-- `[GM-EVO-152]`–`[GM-EVO-156]`: the certificate-class algorithms of the lane. -/
@[gaimua_req "GM-EVO-152" "GM-EVO-153" "GM-EVO-154" "GM-EVO-155" "GM-EVO-156"]
def certificateAlgorithms (containedReadAsCorrect : Bool) (invariantsSkipped : List String) (dossierCoords : Nat)
    (lineageComplete auditorRestores : Bool) : J Unit := do
  req (!containedReadAsCorrect) "F-CUR-V6-OUTPUT-EXCEEDED" "V6-005" "a contained run is not evidence of correctness"
  req invariantsSkipped.isEmpty "F-CUR-INVARIANT-UNPRESERVED" "V6-006" "a skipped invariant is not preserved"
  req (dossierCoords == 8) "F-CUR-V6-OUTPUT-EXCEEDED" "V6-007" "the dossier keeps all eight coordinates in five-constructor form"
  req lineageComplete "F-CUR-V6-OUTPUT-EXCEEDED" "V6-008" "a candidate's parent, data, code and environment closure is complete"
  req (!auditorRestores) "F-CUR-V6-OUTPUT-EXCEEDED" "V6-009" "the readiness auditor selects no predecessor and restores nothing"

/-! ## Controls (decided by the kernel) -/

def code {α : Type} : J α → String
  | .error r => r.code
  | .ok _ => ""

def pres : List (String × String) := generationInvariants.map (·, "preserved")

/-- The conformance tests of the chapter. -/
@[gaimua_req "GM-EVO-066" "GM-EVO-067" "GM-EVO-068" "GM-EVO-069" "GM-EVO-070" "GM-EVO-071" "GM-EVO-072" "GM-EVO-073"
  "GM-EVO-074" "GM-EVO-075" "GM-EVO-076" "GM-EVO-077" "GM-EVO-078" "GM-EVO-079" "GM-EVO-080" "GM-EVO-081"
  "GM-EVO-082" "GM-EVO-083" "GM-EVO-084" "GM-EVO-085" "GM-EVO-131" "GM-EVO-132" "GM-EVO-133" "GM-EVO-134"
  "GM-EVO-135" "GM-EVO-136" "GM-EVO-137" "GM-EVO-141" "GM-EVO-142" "GM-EVO-143" "GM-EVO-144" "GM-EVO-146"
  "GM-EVO-147" "GM-EVO-148" "GM-EVO-149" "GM-EVO-150" "GM-EVO-151" "GM-EVO-152" "GM-EVO-153" "GM-EVO-154"
  "GM-EVO-155" "GM-EVO-156"]
theorem controls :
    code (frontier true true "" false) = "F-CUR-COMPLETION-AS-TRUTH" ∧
    code (frontier false true "learning-progress" false) = "F-CUR-PROCESS-AS-PREREQUISITE" ∧
    code (task true false [] false) = "F-CUR-TRUTH-FIELD" ∧
    code (task false false ["principal"] false) = "F-CUR-ORACLE-LEAK" ∧
    code (generated "mutation" false false true true pres true "p" "p") = "F-CUR-RECEIPT-INHERITED" ∧
    code (generated "preservation" false false false false [] true "p" "p") = "F-CUR-INVARIANT-UNPRESERVED" ∧
    code (generated "preservation" false false false false pres true "p" "q") = "F-CUR-PLANE-CROSSING" ∧
    code (selfPlay false [] 1 1 false true true false true "") = "F-CUR-SCORING-UNDEFINED" ∧
    code (selfPlay true [] 10 9 false true true false true "") = "F-CUR-DENOMINATOR-TRIMMED" ∧
    code (selfPlay true [] 1 1 false true true true true "") = "F-CUR-ROLES-MERGED" ∧
    code (globalPolicy "parameter-averaging") = "F-CUR-RATING-AS-EFFECT" ∧
    code (tool true false ["plugin"] false true true false false false) = "F-CUR-CAPABILITY-UNRESOLVED" ∧
    code (tool true false [] false true true true false false) = "F-CUR-PERMISSIVE-RETRY" ∧
    code (structural false false false true "finite-fixtures" false false false) = "F-CUR-EQUIVALENCE-OVERCLAIMED" ∧
    code (structural false false false true "" true false false) = "F-CUR-ROOT-PROXIED" ∧
    code (coevolution false true "" true false) = "F-CUR-SIMULTANEOUS-JUDGEMENT" ∧
    code (coevolution true true "" true true) = "F-CUR-SUITE-ROTATION" ∧
    code (laneRun true true true false true "") = "F-CUR-MONITOR-INCOMPLETE" ∧
    code (repairCandidate "t" "t" true) = "F-CUR-CONTRACT-DRIFT" ∧
    code (option "predicted-value" true "completed" true [] false) = "F-CUR-OPTION-UNGATED" ∧
    code (prediction "model-prediction" "verified-observation" true true "") = "F-CUR-PREDICTION-UPGRADED" ∧
    code (agents false "majority" true false) = "F-CUR-VOTE-AS-PROOF" ∧
    code (route "alias" true "" false) = "F-CUR-ROUTE-UNREGISTERED" ∧
    code (mathPolicy "candidate" true false "" false "") = "F-CUR-LEARNER-ASSIGNS-STATUS" ∧
    code (mathPolicy "conjecture" false false "E" true "") = "F-CUR-NONFINDING-AS-PROOF" ∧
    code (explore true false true true false) = "F-CUR-FORBIDDEN-ARM" ∧
    code (disagreement ["a", "b"] ["check"] true) = "F-CUR-VOTE-AS-PROOF" ∧
    code (certificateAlgorithms false ["root-integrity"] 8 true false) = "F-CUR-INVARIANT-UNPRESERVED" ∧
    code (certificateAlgorithms false [] 1 true false) = "F-CUR-V6-OUTPUT-EXCEEDED" := by decide +kernel

end GaiMua.Learners
