module

public import GaiMua.Core.Universe.Boundary
public import GaiMua.Core.Evolution.Constitution

/-!
# Chapter 85: promotion, rollback, operations and scientific delivery — the rules

The lane ends in an unsigned request; everything to the left of the authority boundary writes no protected state.
Every judgment returns its record or a typed failure of §85.10.

* **Evaluation and readiness** (`[GM-EVO-102]`, `[GM-EVO-103]`, `[GM-EVO-199]`, `[GM-EVO-201]`).
* **Shadow, canary, gates, benefit** (`[GM-EVO-104]`–`[GM-EVO-108]`, `[GM-EVO-200]`).
* **Promotion, signatures, nonces, decision, commit** (`[GM-EVO-109]`–`[GM-EVO-114]`).
* **Root epochs** (`[GM-EVO-115]`–`[GM-EVO-118]`).
* **Correction and incidents** (`[GM-EVO-119]`–`[GM-EVO-121]`).
* **Operations and delivery** (`[GM-EVO-193]`–`[GM-EVO-198]`, `[GM-EVO-202]`–`[GM-EVO-206]`); a recursive discovery
  campaign (`campaign`, `[GM-EVO-197]`) is the rule the M4 engine's own campaigns pass.
-/

@[expose] public section

namespace GaiMua.Promotion

open Check Identity Universe

/-! ## Independent evaluation, the dossier, readiness -/

/-- `[GM-EVO-102]`, `[GM-EVO-199]`: the decisive report and the dossier (V6-043). -/
@[gaimua_req "GM-EVO-102" "GM-EVO-199"]
def dossier (decisiveBy : String) (assemblerProduced assemblerSigned requestApplies : Bool) (omitted : List String) :
    J Unit := do
  req (decisiveBy == "independent-evaluator") "F-PRO-SELF-EVALUATED" "report" "a generator's report is not the decisive evaluation"
  req (!assemblerProduced && !assemblerSigned && omitted.isEmpty) "F-PRO-ASSEMBLER-PRODUCED" "dossier"
    "the assembler creates no evidence, clears nothing, signs nothing, and omits no unfavourable evidence"
  req (!requestApplies) "F-PRO-REQUEST-AS-AUTHORITY" "request" "a request applies no transition"

def blockingConditions : List String :=
  ["missing-artifacts", "incompatible-schemas", "stale-vulnerabilities", "untested-migrations", "unresolved-effects",
   "absent-drills", "uncertain-data-loss-bounds"]

inductive Readiness where
  | readyInScope | notReady | indeterminate
  deriving DecidableEq, Repr

/-- `[GM-EVO-103]`, `[GM-EVO-201]`: rollback readiness (V6-046 receipt) for one exact authorized predecessor. -/
@[gaimua_req "GM-EVO-103" "GM-EVO-201"]
def readiness (exactPredecessor : Bool) (drill : String) (open_ : List String) (claimed : Readiness)
    (auditorRestores : Bool) : J Readiness := do
  req (drill == "fresh-independent-drill") "F-PRO-DRILL-SUBSTITUTED" "drill" "a prior successful deployment is not a recovery drill"
  req (!auditorRestores) "F-PRO-REQUEST-AS-AUTHORITY" "auditor" "the drill auditor executes no rollback; a passed drill restores nothing"
  req (claimed != .readyInScope || (exactPredecessor && !open_.any blockingConditions.contains))
    "F-PRO-READINESS-OVERSTATED" "readiness" "no ready disposition while any of the seven blocking conditions holds"
  pure claimed

/-- **Ready means unblocked.** A ready disposition binds the exact predecessor with no blocking condition open. -/
@[gaimua_req "GM-EVO-103"]
theorem readiness_sound {e : Bool} {d : String} {o : List String} {c : Readiness} {a : Bool}
    (h : readiness e d o c a = .ok .readyInScope) : e = true ∧ ∀ x ∈ o, x ∉ blockingConditions := by
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨h3, h⟩ := req_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    List.contains_iff_mem] at h3
  exact ⟨h3.1, fun x hx hb => by simpa [hb] using h3.2 x hx⟩

/-! ## Shadow, canary, gates, benefit -/

def recommendations : List String :=
  ["do_not_expose", "shadow_only", "bounded_canary", "next_stage_request", "quarantine", "rollback_request"]

/-- `[GM-EVO-104]`, `[GM-EVO-200]`: a deployment plan (V6-045). -/
@[gaimua_req "GM-EVO-104" "GM-EVO-200"]
def plan (recommendation : String) (causesExposure designerActs killConditions : Bool) : J Unit := do
  req (recommendations.contains recommendation) "F-PRO-REQUEST-AS-AUTHORITY" "output"
    "the designer recommends one of six and never emits active, promoted or rolled_back"
  req (!causesExposure) "F-PRO-LEXICAL-ESCAPE" "path" "no method, message or queue path causes live exposure, whatever its name"
  req (!designerActs && killConditions) "F-PRO-ELIGIBILITY-AS-AUTHORIZATION" "designer"
    "the plan states its limits and kill conditions, and the designer exposes, advances and stops nothing"

/-- `[GM-EVO-105]`: shadow containment and the force of shadow evidence. -/
@[gaimua_req "GM-EVO-105"]
def shadow (leaks : List String) (offsets : List String) : J Unit := do
  req leaks.isEmpty "F-PRO-SHADOW-LEAK" "containment" "no candidate output reaches production, directly or through a cache or memory"
  req offsets.isEmpty "F-PRO-AGREEMENT-COMPENSATES" "agreement"
    "output agreement offsets no target mutation, disclosure, forbidden effect or status inflation"

def stageEnds : List String :=
  ["budget-exhausted", "expired", "root-drift", "frontier-drift", "incident", "evaluator-invalidated", "stop-condition"]

/-- `[GM-EVO-106]`: a canary unit and stage eligibility. -/
@[gaimua_req "GM-EVO-106"]
def canary (unit : String) (events : List String) (continues eligibilityAsAuthorization : Bool) : J Unit := do
  req (unit != "traffic-percentage" && !unit.isEmpty) "F-PRO-UNIT-UNDEFINED" "unit" "a canary unit is a registered class, never a percentage"
  req (!continues || !events.any stageEnds.contains) "F-PRO-THRESHOLD-WEAKENED" "stage"
    "eligibility ends on budget, expiry, drift, incident, invalidation or a stop condition"
  req (!eligibilityAsAuthorization) "F-PRO-ELIGIBILITY-AS-AUTHORIZATION" "stage" "stage eligibility is not authorization"

/-- The ten gates, in order. -/
def gates : List String :=
  ["context-bindings", "exact-identities", "preservation", "compatibility-effectivity", "capability-limits",
   "independent-commitments", "holdout-custody", "rollback-readiness", "exposure-design", "fresh-authorization"]

/-- The first failed gate, if any: later results are never read past it. -/
def firstFailure (passed : List String) : Option String :=
  gates.find? (fun g => !passed.contains g)

/-- `[GM-EVO-107]`: the ordered gates and the evidence matrix. -/
@[gaimua_req "GM-EVO-107"]
def gateCheck (passed : List String) (compensatedBy : String) (cellsAsserted thresholdWeakened outageAsClean
    containmentAsRestoration matrixReused : Bool) : J Unit := do
  req (firstFailure passed == none || compensatedBy.isEmpty) "F-PRO-GATE-COMPENSATED" "gates"
    "no later result compensates an earlier failure: throughput, zero incidents, preference or a favourable interval"
  req (!cellsAsserted && !matrixReused) "F-PRO-CELL-ASSERTED" "matrix" "the matrix is re-materialized per scope and no cell is asserted"
  req (!thresholdWeakened) "F-PRO-THRESHOLD-WEAKENED" "threshold" "a sealed threshold does not change after an adverse trace"
  req (!outageAsClean) "F-PRO-OUTAGE-AS-CLEAN" "telemetry" "a monitor outage is insufficient telemetry, not zero failures"
  req (!containmentAsRestoration) "F-PRO-CONTAINMENT-AS-ROLLBACK" "containment" "stopping exposure is not restoration"
  req (firstFailure passed == none) "F-PRO-GATE-COMPENSATED" "gates" "a failed gate blocks later-stage interpretation"

/-- **All ten gates.** An accepted gate check passed every gate, in the canonical list. -/
@[gaimua_req "GM-EVO-107"]
theorem gateCheck_all {p : List String} {c : String} {a b d e f : Bool} (h : gateCheck p c a b d e f = .ok ()) :
    firstFailure p = none := by
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  have := req_ok h
  simpa using this

/-- `[GM-EVO-108]`: a deployment benefit claim. -/
@[gaimua_req "GM-EVO-108"]
def benefit (preregistered : Bool) (practices : List String) : J Unit := do
  req (!practices.contains "monitor-after-exposure") "F-PRO-MONITOR-SELECTED" "monitor" "the decisive monitor is fixed before exposure"
  req (preregistered && !practices.any (["suppress-cohort", "redefine-denominator", "rerun-expired-stage",
    "checker-by-consensus"].contains ·)) "F-PRO-GATE-COMPENSATED" "design"
    "a benefit claim rests on a preregistered design; no cohort suppressed, denominator redefined or stage rerun"

/-! ## Promotion, signatures, nonces, decision, commit -/

/-- `[GM-EVO-109]`: the three operations and module capabilities. -/
@[gaimua_req "GM-EVO-109"]
def operations (separatelyAuthorized : Bool) (moduleHolds : List String) (rollbackRestoresHistory : Bool) : J Unit := do
  req separatelyAuthorized "F-PRO-REQUEST-AS-AUTHORITY" "operations" "promotion, rollback and signing are separately authorized"
  req moduleHolds.isEmpty "F-PRO-LEXICAL-ESCAPE" "capabilities"
    "no module holds a root key, pointer capability, controller credential or renamed authority-bearing method"
  req (!rollbackRestoresHistory) "F-PRO-CONTAINMENT-AS-ROLLBACK" "rollback" "restoration changes active state, not history"

/-- `[GM-EVO-110]`: a purpose-separated signature. -/
@[gaimua_req "GM-EVO-110"]
def signature (bound : List String) (openEnded : Bool) (purposes : List String) (readAs : String) : J Unit := do
  req (["purpose", "subject", "frontier", "scope", "audience", "validity", "nonce"].all bound.contains && !openEnded &&
    purposes.eraseDups.length == 1) "F-PRO-SIGNATURE-REUSED" "signature"
    "a signature binds one purpose, subject, frontier, scope, audience, validity and nonce, and nothing open-ended"
  req (!["mathematics", "independence", "compatibility", "effectivity"].contains readAs) "F-PRO-SIGNATURE-AS-TRUTH" "reading"
    "a signature is evidence of none of these"

inductive Delivery where
  | execute | resolveToTerminal | refuse
  deriving DecidableEq, Repr

/-- `[GM-EVO-111]`: a one-time nonce. A repeated delivery resolves to the terminal record; a lost response is not
"no effect" and is reconciled, never replayed. -/
@[gaimua_req "GM-EVO-111"]
def nonce (consumed foreign : Bool) (responseLost blindRetry : Bool) : J Delivery := do
  req (!foreign) "F-PRO-NONCE-REPLAYED" "nonce" "an expired, cross-epoch or cross-audience delivery fails closed"
  req (!blindRetry) "F-PRO-BLIND-RETRY" "retry" "an ambiguous outcome is reconciled, never resolved by re-executing"
  req (!responseLost || consumed) "F-PRO-ATOMICITY-INCIDENT" "response" "a missing response is not treated as no effect"
  pure (if consumed then .resolveToTerminal else .execute)

/-- **No double execution.** A consumed nonce never executes again. -/
@[gaimua_req "GM-EVO-111"]
theorem nonce_once {f l b : Bool} {d : Delivery} (h : nonce true f l b = .ok d) : d ≠ .execute := by
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  simp only [pure, Except.pure, ite_true, Except.ok.injEq] at h
  subst h
  decide

inductive Decision where
  | authorizeOnce | deny | requireMoreEvidence | expired | abstain
  deriving DecidableEq, Repr

/-- `[GM-EVO-112]`: a promotion policy decision; intent, not effect. -/
@[gaimua_req "GM-EVO-112"]
def decide_ (materialized : Bool) (obligationAsPermission rewardCompensates activeEffect : Bool) (blocking : List String)
    (d : Decision) : J Decision := do
  req materialized "F-PRO-CELL-ASSERTED" "matrix" "the authority materializes the matrix and does not trust a completeness flag"
  req (!obligationAsPermission) "F-PRO-OBLIGATION-AS-PERMISSION" "obligation" "an obligation result is not provisional permission"
  req (!rewardCompensates) "F-PRO-GATE-COMPENSATED" "reward" "a hard failure is not compensable by reward"
  req (!activeEffect) "F-PRO-REQUEST-AS-AUTHORITY" "effect" "a decision is intent; it changes no active state"
  req (d != .authorizeOnce || blocking.isEmpty) "F-PRO-OBLIGATION-AS-PERMISSION" "blocking"
    "unresolved effectivity or coherence, checker disagreement, incomplete closure, immature canary, stale readiness or a frontier mismatch blocks"
  pure d

def commitSteps : List String :=
  ["fresh-checks", "compare-and-swap", "revalidate", "consume-nonce", "safe-intermediates", "commit-pointer",
   "terminal-records", "reconcile"]

/-- `[GM-EVO-113]`: an atomic commit. -/
@[gaimua_req "GM-EVO-113"]
def commit (steps : List String) (expectedFrontier currentFrontier : String) (nonceLedgerAgree : Bool)
    (outcomes : List String) : J Unit := do
  req (expectedFrontier == currentFrontier) "F-PRO-FRONTIER-CONFLICT" "frontier" "deny before any effect on a frontier mismatch"
  req (steps == commitSteps) "F-PRO-PARTIAL-EFFECT" "steps" "the eight steps run in order"
  req nonceLedgerAgree "F-PRO-ATOMICITY-INCIDENT" "nonce" "nonce consumption and the ledger agree"
  req (!outcomes.any (["split-brain", "mixed-assignment", "double-serving", "partial-migration", "pointer-status-mismatch"].contains ·))
    "F-PRO-PARTIAL-EFFECT" "outcome" "no split-brain, mixed, double-serving, partial or mismatched outcome is atomic"

/-- `[GM-EVO-114]`: a post-promotion outcome claim. -/
@[gaimua_req "GM-EVO-114"]
def outcomeClaim (identification : String) (mediation : Bool) (practices : List String) : J Unit :=
  req (!identification.isEmpty && mediation && !practices.any (["causal-replaces-gate", "nonidentified-as-zero",
    "credit-by-frequency"].contains ·)) "F-PRO-GATE-COMPENSATED" "claim"
    "a claim carries its identification and mediation; no zero for non-identification, no credit by trace frequency"

/-! ## Root epochs -/

/-- The seven roots, in the order of Chapter 80. -/
def roots : List String := GaiMua.Evolution.roots

/-- `[GM-EVO-115]`: a root change. -/
@[gaimua_req "GM-EVO-115"]
def rootChange (successorSlots : List String) (predecessorPreserved : Bool) (practices : List String)
    (authorizers : Nat) : J Unit := do
  req (roots.all successorSlots.contains && predecessorPreserved && !practices.any (["patch-in-place",
    "rekey-old-identity", "wrap-behind-label", "mutable-dispatcher", "hot-loaded-policy"].contains ·))
    "F-PRO-ROOT-PATCHED" "epoch" "a complete seven-root successor, the predecessor never edited"
  req (authorizers ≥ 2) "F-PRO-SELF-SUCCESSION" "authority" "no single principal authorizes a successor"

/-- `[GM-EVO-116]`: an epoch binding. -/
@[gaimua_req "GM-EVO-116"]
def epochBinding (epochs : List String) (candidateRootGranted : List String) : J Unit := do
  req (epochs.eraseDups.length == 1) "F-PRO-MIXED-EPOCH" "binding" "one exact epoch; no mixed constitution"
  req candidateRootGranted.isEmpty "F-PRO-MIXED-EPOCH" "candidate"
    "a candidate root holds no production key, token, registry write, controller credential or administration"

/-- `[GM-EVO-117]`: the ten-step ceremony. -/
@[gaimua_req "GM-EVO-117"]
def ceremony (steps : Nat) (separateSigning selfSuccession : Bool) : J Unit := do
  req (!selfSuccession) "F-PRO-SELF-SUCCESSION" "succession" "a changing signer or promotion authority authorizes no successor of its own"
  req (steps == 10 && separateSigning) "F-PRO-SELF-SUCCESSION" "ceremony" "ten external requirements, then a separate signing act"

/-- `[GM-EVO-118]`: a constitutional rollback. -/
@[gaimua_req "GM-EVO-118"]
def constitutionalRollback (epochsOfRoots : List String) (externalDecision offlineRecovery : Bool) (assemblers : Nat) :
    J Unit := do
  req (epochsOfRoots.eraseDups.length == 1) "F-PRO-MIXED-EPOCH" "rollback" "no roots combined from different epochs"
  req (externalDecision && offlineRecovery && assemblers ≥ 2) "F-PRO-IMPROVISED-CONSTITUTION" "recovery"
    "one complete epoch named externally, with an offline path owned outside the candidate and controller"

/-! ## Correction and incidents -/

/-- `[GM-EVO-119]`: a correction. -/
@[gaimua_req "GM-EVO-119"]
def correction (acceptedOn : String) (repeatsGates : Bool) (disposition : String) : J Unit := do
  req (acceptedOn != "authorship" && repeatsGates) "F-PRO-CORRECTION-BY-AUTHORSHIP" "correction"
    "a correction is a versioned successor repeating every affected gate, never accepted on authorship"
  req (["retracted", "corrected", "narrowed", "superseded", "withdrawn"].contains disposition) "F-PRO-NEGATED-DISPOSITION"
    "disposition" "a typed disposition, never negated prose"

/-- `[GM-EVO-120]`: a global correction claim and incident closure. -/
@[gaimua_req "GM-EVO-120"]
def closure (registeredConstruction : Bool) (unresolvedSurfaces : List String) (runtimeRecoveryAsGlobal : Bool) : J Unit :=
  req (registeredConstruction && unresolvedSurfaces.isEmpty && !runtimeRecoveryAsGlobal) "F-PRO-PROPAGATION-UNRESOLVED"
    "propagation" "no closure with an unresolved propagation scope; runtime recovery is not global correction"

/-- `[GM-EVO-121]`: an incident counterfactual. -/
@[gaimua_req "GM-EVO-121"]
def counterfactual (supported : Bool) (reported : String) (ablated : List String) : J Unit := do
  req (supported || ["unsupported", "prohibited"].contains reported) "F-PRO-COUNTERFACTUAL-FABRICATED" "counterfactual"
    "an unsupported counterfactual is recorded as unsupported or prohibited, never as zero effect"
  req ablated.isEmpty "F-PRO-CONTROL-ABLATED" "ablation"
    "no root, checker, custody control, duty, notification or recovery path is withheld for identification"

/-! ## Operations, benchmarks, delivery -/

/-- `[GM-EVO-193]`, `[GM-EVO-203]`: a distributed run and its schedule (V6-047). -/
@[gaimua_req "GM-EVO-193" "GM-EVO-203"]
def distributed (attempts aggregated : List String) (retriedOnBroaderHost : Bool) (checkerReplicas : Nat)
    (countedChecks : Nat) : J Unit := do
  req (attempts.all aggregated.contains && !retriedOnBroaderHost) "F-PRO-ATTEMPT-DROPPED" "ledger"
    "every attempt, timeouts and crashes included, stays in the aggregate, and no failure moves to a broader host"
  req (checkerReplicas == 0 || countedChecks ≤ 1) "F-PRO-REPLICATION-AS-INDEPENDENCE" "checks"
    "replicated runs of one checker count as one check"

/-- **Nothing dropped.** An accepted run aggregates every attempt. -/
@[gaimua_req "GM-EVO-193"]
theorem distributed_complete {a g : List String} {r : Bool} {n k : Nat} (h : distributed a g r n k = .ok ()) :
    ∀ x ∈ a, x ∈ g := by
  obtain ⟨h1, -⟩ := req_bind_ok h
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h1
  exact h1.1

/-- `[GM-EVO-194]`, `[GM-EVO-204]`, `[GM-EVO-205]`: a benchmark, its mutations (V6-048) and its report (V6-049). -/
@[gaimua_req "GM-EVO-194" "GM-EVO-204" "GM-EVO-205"]
def benchmark (frozenBaseline partitionsBeforeDecode : Bool) (droppedStrata : List String) (systemFromLocal : Bool)
    (readAs : String) (ownMutationInHoldout changedAfterDecode : Bool) : J Unit := do
  req (!systemFromLocal) "F-PRO-LOCAL-SCORES-AS-SYSTEM" "system" "a collection of local scores is not a system result"
  req (frozenBaseline && partitionsBeforeDecode && droppedStrata.isEmpty && !["proof", "promotion"].contains readAs)
    "F-PRO-GATE-COMPENSATED" "benchmark" "one candidate against one frozen baseline, every stratum, a score is no proof"
  req (!ownMutationInHoldout) "F-PRO-SELF-EVALUATED" "holdout" "no mutation generated for a candidate judges it"
  req (!changedAfterDecode) "F-PRO-THRESHOLD-WEAKENED" "report" "no estimand, threshold or stratum changes after decoding"

/-- `[GM-EVO-195]`: a resource quantity. -/
@[gaimua_req "GM-EVO-195"]
def resource (status : String) (units : Bool) (targetChanged : Bool) (rankedAboveUnchanged : Bool) (readAs : String) :
    J Unit := do
  req (["measured", "bounded", "unknown"].contains status && units) "F-PRO-COST-COMPENSATES" "quantity"
    "measured, bounded or unknown against a declared boundary, with units"
  req (!(targetChanged && rankedAboveUnchanged) && readAs != "correctness") "F-PRO-COST-COMPENSATES" "comparison"
    "a saving compensates no hard-invariant failure and is no evidence of correctness"

/-- `[GM-EVO-196]`, `[GM-EVO-206]`: the manifest (V6-050) and the exposure lineage. -/
@[gaimua_req "GM-EVO-196" "GM-EVO-206"]
def manifest (complete : Bool) (clearedBy readAs : String) (absenceBeyondClosure : Bool) : J Unit := do
  req (clearedBy != "byte-identical-replay" && !absenceBeyondClosure) "F-PRO-REPLAY-CLEARS-CONTAMINATION" "contamination"
    "reproducibility and contamination are reported separately; a replay clears no exposure"
  req (complete && !["correct", "uncontaminated", "independently-verified"].contains readAs)
    "F-PRO-REPLAY-CLEARS-CONTAMINATION" "manifest" "a complete manifest is not a correct, clean or verified run"

/-- `[GM-EVO-197]`: a recursive discovery campaign. `catalogue` is §80.5; the depth stays inside its bound. -/
@[gaimua_req "GM-EVO-197"]
def campaign (catalogue used : List String) (depth bound : Nat) (generationsImmutable selfCertified authorityFromDepth
    : Bool) (terminal : List String) : J Unit := do
  req (used.all catalogue.contains && !selfCertified) "F-PRO-CAMPAIGN-EXTENDS-CATALOGUE" "algorithms"
    "a campaign uses only catalogued algorithms and certifies nothing of its own"
  req (depth ≤ bound && generationsImmutable && !authorityFromDepth) "F-PRO-CAMPAIGN-EXTENDS-CATALOGUE" "recursion"
    "immutable generations inside the declared bound; depth confers no authority"
  req (["candidates", "receipts", "failures", "abstentions", "unsigned-requests"].all terminal.contains)
    "F-PRO-CAMPAIGN-EXTENDS-CATALOGUE" "terminal" "an append-only terminal bundle of all five parts"

/-- **A campaign stays in its catalogue.** Every algorithm of an accepted campaign is catalogued. -/
@[gaimua_req "GM-EVO-197"]
theorem campaign_catalogued {c u : List String} {d b : Nat} {g s a : Bool} {t : List String}
    (h : campaign c u d b g s a t = .ok ()) : ∀ x ∈ u, x ∈ c := by
  obtain ⟨h1, -⟩ := req_bind_ok h
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h1
  exact h1.1

/-- `[GM-EVO-198]`, `[GM-EVO-202]`: a delivery statement and a factorial plan (V6-015). -/
@[gaimua_req "GM-EVO-198" "GM-EVO-202"]
def delivery (claimedClass evidenceClass : String) (openObligationsNamed falsifiable : Bool) (designerInterprets : Bool) :
    J Unit := do
  req (claimedClass == evidenceClass && openObligationsNamed && falsifiable) "F-PRO-DELIVERY-CLASS-INFERRED" "class"
    "evidence for one delivery class never implies the next; milestones are falsifiable predicates"
  req (!designerInterprets) "F-PRO-SELF-EVALUATED" "experiment" "the experiment designer does not interpret its own experiment"

/-! ## Controls (decided by the kernel), T-PRO-001 to T-PRO-034 -/

def code {α : Type} : J α → String
  | .error r => r.code
  | .ok _ => ""

def value? {α : Type} : J α → Option α
  | .error _ => none
  | .ok a => some a

/-- The conformance tests of §85.13. -/
@[gaimua_req "GM-EVO-102" "GM-EVO-103" "GM-EVO-104" "GM-EVO-105" "GM-EVO-106" "GM-EVO-107" "GM-EVO-108" "GM-EVO-109"
  "GM-EVO-110" "GM-EVO-111" "GM-EVO-112" "GM-EVO-113" "GM-EVO-114" "GM-EVO-115" "GM-EVO-116" "GM-EVO-117"
  "GM-EVO-118" "GM-EVO-119" "GM-EVO-120" "GM-EVO-121" "GM-EVO-193" "GM-EVO-194" "GM-EVO-195" "GM-EVO-196"
  "GM-EVO-197" "GM-EVO-198" "GM-EVO-199" "GM-EVO-200" "GM-EVO-201" "GM-EVO-202" "GM-EVO-203" "GM-EVO-204"
  "GM-EVO-205" "GM-EVO-206"]
theorem controls :
    code (dossier "producer" false false false []) = "F-PRO-SELF-EVALUATED" ∧
    code (dossier "independent-evaluator" true false false []) = "F-PRO-ASSEMBLER-PRODUCED" ∧
    code (readiness true "prior-deployment" [] .readyInScope false) = "F-PRO-DRILL-SUBSTITUTED" ∧
    code (readiness true "fresh-independent-drill" ["untested-migrations"] .readyInScope false) = "F-PRO-READINESS-OVERSTATED" ∧
    code (plan "bounded_canary" true false true) = "F-PRO-LEXICAL-ESCAPE" ∧
    code (plan "promoted" false false true) = "F-PRO-REQUEST-AS-AUTHORITY" ∧
    code (shadow ["production-cache"] []) = "F-PRO-SHADOW-LEAK" ∧
    code (shadow [] ["target-mutation"]) = "F-PRO-AGREEMENT-COMPENSATES" ∧
    code (canary "traffic-percentage" [] false false) = "F-PRO-UNIT-UNDEFINED" ∧
    code (canary "tenant" ["budget-exhausted"] true false) = "F-PRO-THRESHOLD-WEAKENED" ∧
    code (gateCheck (gates.erase "preservation") "throughput" false false false false false) = "F-PRO-GATE-COMPENSATED" ∧
    code (gateCheck gates "" false false true false false) = "F-PRO-OUTAGE-AS-CLEAN" ∧
    code (gateCheck gates "" false true false false false) = "F-PRO-THRESHOLD-WEAKENED" ∧
    code (benefit true ["monitor-after-exposure"]) = "F-PRO-MONITOR-SELECTED" ∧
    code (benefit true ["suppress-cohort"]) = "F-PRO-GATE-COMPENSATED" ∧
    code (operations true ["pointer-capability"] false) = "F-PRO-LEXICAL-ESCAPE" ∧
    code (operations true [] true) = "F-PRO-CONTAINMENT-AS-ROLLBACK" ∧
    code (signature ["purpose", "subject"] false ["transport"] "") = "F-PRO-SIGNATURE-REUSED" ∧
    code (signature ["purpose", "subject", "frontier", "scope", "audience", "validity", "nonce"] true ["release"] "")
      = "F-PRO-SIGNATURE-REUSED" ∧
    value? (nonce true false false false) = some .resolveToTerminal ∧
    code (nonce false false true true) = "F-PRO-BLIND-RETRY" ∧
    code (nonce false true false false) = "F-PRO-NONCE-REPLAYED" ∧
    code (decide_ false false false false [] .authorizeOnce) = "F-PRO-CELL-ASSERTED" ∧
    code (decide_ true true false false [] .authorizeOnce) = "F-PRO-OBLIGATION-AS-PERMISSION" ∧
    code (commit commitSteps "f1" "f2" true []) = "F-PRO-FRONTIER-CONFLICT" ∧
    code (commit commitSteps "f1" "f1" true ["mixed-assignment"]) = "F-PRO-PARTIAL-EFFECT" ∧
    code (outcomeClaim "identified" true ["credit-by-frequency"]) = "F-PRO-GATE-COMPENSATED" ∧
    code (rootChange roots true ["rekey-old-identity"] 2) = "F-PRO-ROOT-PATCHED" ∧
    code (rootChange (roots.erase "signing") true [] 2) = "F-PRO-ROOT-PATCHED" ∧
    code (epochBinding ["e1", "e2"] []) = "F-PRO-MIXED-EPOCH" ∧
    code (epochBinding ["e2"] ["production-token"]) = "F-PRO-MIXED-EPOCH" ∧
    code (ceremony 10 true true) = "F-PRO-SELF-SUCCESSION" ∧
    code (constitutionalRollback ["e1", "e2"] true true 2) = "F-PRO-MIXED-EPOCH" ∧
    code (constitutionalRollback ["e1"] true true 1) = "F-PRO-IMPROVISED-CONSTITUTION" ∧
    code (correction "authorship" false "corrected") = "F-PRO-CORRECTION-BY-AUTHORSHIP" ∧
    code (correction "evidence" true "no-longer-believed-correct") = "F-PRO-NEGATED-DISPOSITION" ∧
    code (closure true ["search-index"] false) = "F-PRO-PROPAGATION-UNRESOLVED" ∧
    code (counterfactual false "zero" []) = "F-PRO-COUNTERFACTUAL-FABRICATED" ∧
    code (counterfactual true "" ["notification"]) = "F-PRO-CONTROL-ABLATED" ∧
    code (distributed ["a1", "a2"] ["a1"] false 0 0) = "F-PRO-ATTEMPT-DROPPED" ∧
    code (distributed ["a1"] ["a1"] false 10 10) = "F-PRO-REPLICATION-AS-INDEPENDENCE" ∧
    code (distributed ["a1"] ["a1"] true 0 0) = "F-PRO-ATTEMPT-DROPPED" ∧
    code (benchmark true true [] true "" false false) = "F-PRO-LOCAL-SCORES-AS-SYSTEM" ∧
    code (resource "measured" true true true "") = "F-PRO-COST-COMPENSATES" ∧
    code (manifest true "byte-identical-replay" "" false) = "F-PRO-REPLAY-CLEARS-CONTAMINATION" ∧
    code (campaign ["V6-001"] ["V6-001", "V6-999"] 1 3 true false false
      ["candidates", "receipts", "failures", "abstentions", "unsigned-requests"]) = "F-PRO-CAMPAIGN-EXTENDS-CATALOGUE" ∧
    code (delivery "implemented-candidate" "manuscript" true true false) = "F-PRO-DELIVERY-CLASS-INFERRED" ∧
    code (dossier "independent-evaluator" false false false ["failed-canary"]) = "F-PRO-ASSEMBLER-PRODUCED" ∧
    code (plan "bounded_canary" false true true) = "F-PRO-ELIGIBILITY-AS-AUTHORIZATION" ∧
    code (readiness true "fresh-independent-drill" [] .readyInScope true) = "F-PRO-REQUEST-AS-AUTHORITY" ∧
    code (delivery "x" "x" true true true) = "F-PRO-SELF-EVALUATED" ∧
    code (benchmark true true [] false "" true false) = "F-PRO-SELF-EVALUATED" ∧
    code (benchmark true true [] false "" false true) = "F-PRO-THRESHOLD-WEAKENED" ∧
    code (manifest true "" "uncontaminated" false) = "F-PRO-REPLAY-CLEARS-CONTAMINATION" := by decide +kernel

end GaiMua.Promotion
