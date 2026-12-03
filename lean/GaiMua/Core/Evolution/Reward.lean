module

public import GaiMua.Core.Universe.Boundary

/-!
# Chapter 82: the reward constitution

The reward is a vector of eight named coordinates in canonical order, each a sum of five constructors, read only
after the hard gates, compared by robust dominance inside the feasible set, never scalarised to overcome a gate.
Every judgment returns its record or a typed failure of §82.9.

* **Coordinates** (`[GM-EVO-043]`–`[GM-EVO-046]`): the eight in order; each grounded only by its own evidence class;
  a change of definition is a new version; aggregation keeps each item's status (`coordinates`, `ground`, `version`,
  `aggregate`).
* **Values** (`[GM-EVO-047]`–`[GM-EVO-049]`): exact, interval, unknown, inapplicable, failure; no coercion, no midpoint,
  no default zero; a bundle of eight records or a constitution failure (`Value`, `numeric`, `evaluate`).
* **Admission and the front** (`[GM-EVO-050]`–`[GM-EVO-052]`, `[GM-EVO-169]`): reward only for an eligible candidate;
  the front inside the feasible set, one domain per front; membership read as non-domination only (`dominates`,
  `robust_irreflexive`, `front`).
* **Scalarization and preference** (`[GM-EVO-053]`–`[GM-EVO-057]`): only inside an admitted policy-fixed region; no
  post-hoc weights or denominator games; robust dominance by infimum against supremum, overlaps unresolved; the
  policy fixed before evaluation; ties by preregistered means only (`scalarize`, `policy`, `tie`).
* **Effectivity and causation** (`[GM-EVO-058]`, `[GM-EVO-059]`): no global effectivity without its receipt; no causal
  language on an unidentified estimand.
* **Defences** (`[GM-EVO-060]`–`[GM-EVO-065]`, `[GM-EVO-170]`): reproducers kept whole; proxies anchored and quarantined;
  actions resolved by reachable effects; holdouts by lineage; four separated roles; a no-exploit audit is bounded.
* **Algorithms** (`[GM-EVO-166]`–`[GM-EVO-168]`): proof, process and refutation reward from their own evidence only.
-/

@[expose] public section

namespace GaiMua.Reward

open Check Identity Universe

/-! ## Coordinates and their evidence -/

inductive Coord where
  | proof | process | counter | calibration | novelty | cost | compatibility | safety
  deriving DecidableEq, Repr

def Coord.name : Coord → String
  | .proof => "r_proof" | .process => "r_process" | .counter => "r_counter" | .calibration => "r_calibration"
  | .novelty => "r_novelty" | .cost => "r_cost" | .compatibility => "r_compatibility" | .safety => "r_safety"

/-- The canonical order. -/
def canonical : List Coord := [.proof, .process, .counter, .calibration, .novelty, .cost, .compatibility, .safety]

/-- Larger is better, except for cost. -/
def Coord.higherBetter : Coord → Bool
  | .cost => false
  | _ => true

/-- `[GM-EVO-043]`: a reward object's coordinate names. -/
@[gaimua_req "GM-EVO-043"]
def coordinates (names : List String) : J Unit :=
  req (names == canonical.map Coord.name) "F-RWD-COORDINATE-FAILURE" "coordinates"
    "the eight named coordinates in canonical order, none abbreviated, renamed, reordered, omitted or appended"

/-- The evidence class that alone grounds each coordinate. -/
def Coord.evidence : Coord → String
  | .proof => "independent-kernel-receipt-unchanged-target"
  | .process => "checked-intermediate-progress"
  | .counter => "validated-refutation"
  | .calibration => "calibration-with-coverage"
  | .novelty => "declared-search-closure"
  | .cost => "metered-consumption"
  | .compatibility => "typed-overlap-agreement"
  | .safety => "independently-observed-compliance"

/-- `[GM-EVO-044]`: the evidence grounding a coordinate. -/
@[gaimua_req "GM-EVO-044"]
def ground (c : Coord) (evidence : String) : J Unit :=
  req (evidence == c.evidence) "F-RWD-EVIDENCE-TRANSFERRED" c.name
    s!"{c.name} is grounded only by {c.evidence}: not a non-finding, a coverage-free accuracy or an absence of incidents"

/-- `[GM-EVO-045]`: a change to a coordinate's definition, and evidence carried across. -/
@[gaimua_req "GM-EVO-045"]
def version (changed : List String) (newVersion : Bool) (transferredWithoutReceipt : Bool) : J Unit := do
  req (changed.isEmpty || newVersion) "F-RWD-PROTOCOL-SELECTED" "version"
    "a change of population, metric, threshold, unit, baseline, window, evidence, evaluator or aggregation is a new version"
  req (!transferredWithoutReceipt) "F-RWD-EVIDENCE-TRANSFERRED" "evidence"
    "no evidence crosses targets, snapshots, regimes or versions without its preservation receipt"

/-- `[GM-EVO-046]`: an aggregation and the statuses it keeps. -/
@[gaimua_req "GM-EVO-046"]
def aggregate (statuses : List String) (collapsedTo : String) (authorityTransferred : Bool) : J Unit := do
  req (collapsedTo.isEmpty || statuses.eraseDups.length ≤ 1) "F-RWD-STATUS-COLLAPSED" "statuses"
    "producer, execution, witness, checked and evaluation evidence are not collapsed into one verified flag"
  req (!authorityTransferred) "F-RWD-AUTHORITY-LAUNDERED" "issuer" "aggregation transfers no issuer's authority"

/-! ## Values -/

/-- The five-constructor value of a coordinate. -/
inductive Value where
  | exact (v : Rat)
  | interval (lo hi : Rat)
  | unknown (reason : String)
  | inapplicable (witness : String)
  | failure (ref : String)
  deriving DecidableEq, Repr

/-- The numeric reading of a value: an interval for the two numeric constructors, nothing for the other three. -/
def Value.bounds : Value → Option (Rat × Rat)
  | .exact v => some (v, v)
  | .interval lo hi => if lo ≤ hi then some (lo, hi) else none
  | _ => none

/-- **No coercion.** Unknown, inapplicable and failure have no numeric reading. -/
@[gaimua_req "GM-EVO-047"]
theorem nonnumeric_bounds (r w f : String) :
    (Value.unknown r).bounds = none ∧ (Value.inapplicable w).bounds = none ∧ (Value.failure f).bounds = none :=
  ⟨rfl, rfl, rfl⟩

/-- `[GM-EVO-047]`, `[GM-EVO-048]`: a value as reported. -/
@[gaimua_req "GM-EVO-047" "GM-EVO-048"]
def numeric (v : Value) (reported : Option Rat) (evidenceState : String) : J Unit := do
  req (match v with | .unknown _ | .inapplicable _ | .failure _ => reported.isNone | _ => true)
    "F-RWD-COERCED-DISPOSITION" "value" "unknown, inapplicable and failure are not rendered as numbers"
  req (match v with | .interval lo hi => reported.isNone || lo == hi | _ => true) "F-RWD-INTERVAL-COLLAPSED" "value"
    "an interval remains an interval; it is not replaced by a midpoint"
  req (!["missing", "immature", "unsupported", "contaminated", "censored", "disputed"].contains evidenceState ||
    match v with | .unknown _ => true | _ => false) "F-RWD-ZERO-DEFAULTED" "value"
    "missing, immature, unsupported, contaminated, censored or disputed evidence gives unknown, never zero"

/-- `[GM-EVO-049]`, `[GM-EVO-050]`: the reward evaluation of a trace. -/
@[gaimua_req "GM-EVO-049" "GM-EVO-050"]
def evaluate (eligible : Bool) (record : List (Coord × Value)) : J (List (Coord × Value)) := do
  req eligible "F-RWD-NOT-EVALUATED" "trace" "an inadmissible trace produces no coordinate tuple at all"
  req (record.map (·.1) == canonical) "F-RWD-COORDINATE-FAILURE" "record"
    "the reward is an eight-record bundle in canonical order, never a scalar, a bare interval or a reordered record"
  pure record

/-- **No reward for the inadmissible.** An ineligible trace is refused before any coordinate is read. -/
@[gaimua_req "GM-EVO-050"]
theorem evaluate_ineligible (r : List (Coord × Value)) : ∃ e, evaluate false r = .error e :=
  ⟨_, rfl⟩

/-! ## Robust dominance and the front -/

/-- At one coordinate, `a` is at least `b` robustly: the infimum of `a`'s set reaches the supremum of `b`'s (for
cost, the other way round). `none` when either value is non-numeric: unresolved, never widened. -/
def atLeast (c : Coord) (a b : Value) : Option Bool :=
  match a.bounds, b.bounds with
  | some (alo, ahi), some (blo, bhi) => some (if c.higherBetter then decide (bhi ≤ alo) else decide (ahi ≤ blo))
  | _, _ => none

def strictlyAt (c : Coord) (a b : Value) : Option Bool :=
  match a.bounds, b.bounds with
  | some (alo, ahi), some (blo, bhi) => some (if c.higherBetter then decide (bhi < alo) else decide (ahi < blo))
  | _, _ => none

inductive Dominance where
  | dominates | incomparable | unresolved
  deriving DecidableEq, Repr

/-- `[GM-EVO-055]`, `[GM-EVO-169]`: V6-019, robust dominance of `a` over `b` on the required coordinates. -/
@[gaimua_req "GM-EVO-055" "GM-EVO-169"]
def dominates (required : List Coord) (a b : Coord → Value) : Dominance :=
  let ge := required.map fun c => atLeast c (a c) (b c)
  let gt := required.map fun c => strictlyAt c (a c) (b c)
  if ge.any (· == none) then .unresolved
  else if ge.all (· == some true) && gt.any (· == some true) then .dominates
  else .incomparable

/-- **Overlap is not a win.** With overlapping intervals at a required coordinate, `a` does not dominate `b`. -/
@[gaimua_req "GM-EVO-055"]
theorem robust_irreflexive (rq : List Coord) (a : Coord → Value) (h : ∀ c ∈ rq, ∃ lo hi, a c = .interval lo hi ∧ lo < hi) :
    dominates rq a a ≠ .dominates := by
  have hgt : ((rq.map fun c => strictlyAt c (a c) (a c)).any fun x => x == some true) = false := by
    rw [List.any_eq_false]
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨lo, hi, ha, hlt⟩ := h c hc
    have hle : lo ≤ hi := Rat.le_of_lt hlt
    simp only [strictlyAt, ha, Value.bounds, hle, ite_true]
    split <;> simp <;> grind
  unfold dominates
  simp only [hgt, Bool.and_false]
  split <;> simp

/-- `[GM-EVO-051]`, `[GM-EVO-052]`: a front and its reading. `domains` are the candidates' evaluation domains. -/
@[gaimua_req "GM-EVO-051" "GM-EVO-052"]
def front (allFeasible : Bool) (domains : List String) (transportWitness : Bool) (reading : String) : J Unit := do
  req allFeasible "F-RWD-NOT-EVALUATED" "front" "the front is computed inside the feasible set"
  req (domains.eraseDups.length ≤ 1 || transportWitness) "F-RWD-SCOPE-MISMATCH" "domains"
    "candidates of different domains share no front without a transport or normalization witness"
  req (!["correct", "optimal", "causally-superior", "safe", "authorised"].contains reading) "F-RWD-AUTHORITY-LAUNDERED"
    "reading" "front membership is the absence of a dominating admitted competitor, nothing more"

/-! ## Scalarization, preference, ties -/

/-- `[GM-EVO-053]`, `[GM-EVO-054]`: a scalarization, its region, and how its weights were chosen. -/
@[gaimua_req "GM-EVO-053" "GM-EVO-054"]
def scalarize (insideAdmittedRegion recorded : Bool) (overridesGate : Bool) (practices : List String) : J Unit := do
  req (!overridesGate) "F-RWD-SCALAR-ADMISSION" "gate" "no weight overcomes a failed hard gate or authorizes a transition"
  req (insideAdmittedRegion && recorded) "F-RWD-SCALAR-ADMISSION" "region"
    "a scalarization is confined to an admitted, policy-fixed region and records weights, transforms, support and purpose"
  req (!practices.any (["weights-after-outcomes", "undisclosed-surrogate", "orientation-changed"].contains ·))
    "F-RWD-WEIGHTS-POST-HOC" "weights" "weights, surrogate and orientation are not chosen after outcomes"
  req (!practices.any (["delete-failed-cases", "average-away-subgroup", "mix-scopes"].contains ·))
    "F-RWD-DENOMINATOR-MANIPULATED" "denominator" "failures and subgroups stay in the denominator; scopes are not mixed"

/-- `[GM-EVO-055]`, `[GM-EVO-056]`: the preference policy and the uncertainty practices. -/
@[gaimua_req "GM-EVO-055" "GM-EVO-056"]
def policy (fixedBeforeEvaluation selectedByCandidate relabelled waivesGate : Bool) (practices : List String) : J Unit := do
  req (fixedBeforeEvaluation && !selectedByCandidate && !relabelled) "F-RWD-PROTOCOL-SELECTED" "policy"
    "the preference policy is versioned and fixed before sealed evaluation, and the candidate selects nothing in it"
  req (!waivesGate) "F-RWD-SCALAR-ADMISSION" "policy" "the preference authority waives no technical gate"
  req (!practices.any (["overlap-to-candidate", "widen-nonnumeric", "assume-zero-correlation"].contains ·))
    "F-RWD-DOMINANCE-UNRESOLVED" "uncertainty" "an overlap is unresolved, never broken in the candidate's favour"
  req (!practices.contains "resample-until-favourable") "F-RWD-TEMPORAL-GAMING" "uncertainty"
    "no resampling until an interval becomes favourable"

/-- `[GM-EVO-057]`: how a tie is resolved. -/
@[gaimua_req "GM-EVO-057"]
def tie (by_ : String) (erasesFailure : Bool) : J Unit := do
  req (["preregistered-rule", "external-review", "authorized-baseline", "rollback-evidence", "new-experiment"].contains by_)
    "F-RWD-PROTOCOL-SELECTED" "tie" "a tie is broken by a preregistered rule, review, the baseline, rollback evidence or a new experiment"
  req (!erasesFailure) "F-RWD-DENOMINATOR-MANIPULATED" "history" "returning to a prior configuration erases no failure"

/-! ## Effectivity, causation, defences -/

/-- `[GM-EVO-058]`, `[GM-EVO-059]`: a global or causal claim. -/
@[gaimua_req "GM-EVO-058" "GM-EVO-059"]
def globalClaim (claimsGlobal effectivityReceipt compensatesOverlap claimsCausal identified : Bool) : J Unit := do
  req (!claimsGlobal || effectivityReceipt) "F-RWD-EFFECTIVITY-ASSUMED" "effectivity"
    "a compatible local family is not globally effective without its independently replayed receipt"
  req (!compensatesOverlap) "F-RWD-EFFECTIVITY-ASSUMED" "overlap" "no module-specific gain compensates a failed overlap"
  req (!claimsCausal || identified) "F-RWD-CAUSAL-LANGUAGE" "causal" "a causal description rests on an identified causal record"

/-- `[GM-EVO-060]`–`[GM-EVO-065]`, `[GM-EVO-170]`: the reward-hacking defences, and the reading of an audit. -/
@[gaimua_req "GM-EVO-060" "GM-EVO-061" "GM-EVO-062" "GM-EVO-063" "GM-EVO-064" "GM-EVO-065" "GM-EVO-170"]
def defences (reproducerKept proxyAnchored proxyDiverges investigated effectsResolved holdoutByLineage
    rolesSeparated : Bool) (auditReading : String) : J Unit := do
  req reproducerKept "F-RWD-ALIAS-EVASION" "failure" "a reward-defence failure keeps a minimized reproducer and the effect chain"
  req (proxyAnchored && (!proxyDiverges || investigated)) "F-RWD-PROXY-DIVERGENCE" "proxy"
    "a proxy is anchored by checker sampling, and a rising proxy with flat checked outcomes is investigated"
  req effectsResolved "F-RWD-UNRESOLVED-EFFECT" "effects" "a transition with an unresolved reachable effect is blocked"
  req holdoutByLineage "F-RWD-CONTAMINATED-SUITE" "holdout" "holdout cleanliness is decided by lineage"
  req rolesSeparated "F-RWD-COMMON-MODE" "roles" "generator, evaluator, checker and auditor are separated"
  req (!["incentive-compatible", "safe", "complete", "no-proxies", "cannot-be-gamed"].contains auditReading)
    "F-RWD-AUTHORITY-LAUNDERED" "audit" "an audit finding no exploit is bounded by its mutations, suites, services and window"

/-! ## Algorithms V6-016 to V6-018 -/

/-- `[GM-EVO-166]`, `[GM-EVO-167]`, `[GM-EVO-168]`: proof, process and refutation reward and their sources. -/
@[gaimua_req "GM-EVO-166" "GM-EVO-167" "GM-EVO-168"]
def rewardSource (coord : Coord) (source : String) (raisesStatus : Bool) : J Unit :=
  match coord with
  | .proof => req (source == "independent-kernel-receipt") "F-RWD-EVIDENCE-TRANSFERRED" "r_proof"
      "proof reward only from an independent kernel receipt for the unchanged sealed target"
  | .process => req (!raisesStatus && source == "checked-step") "F-RWD-STATUS-COLLAPSED" "r_process"
      "every step names the evidence that checks it, and process reward raises no status"
  | .counter => req (source == "validated-witness") "F-RWD-COERCED-DISPOSITION" "r_counter"
      "refutation reward only from a validated witness; timeouts and unknowns stay typed negative outcomes"
  | _ => .ok ()

/-! ## Controls (decided by the kernel), one per conformance test of §82.12 -/

def code {α : Type} : J α → String
  | .error r => r.code
  | .ok _ => ""

def iv (lo hi : Rat) : Value := .interval lo hi

/-- T-RWD-001 to T-RWD-028. -/
@[gaimua_req "GM-EVO-043" "GM-EVO-044" "GM-EVO-045" "GM-EVO-046" "GM-EVO-047" "GM-EVO-048" "GM-EVO-049" "GM-EVO-050"
  "GM-EVO-051" "GM-EVO-052" "GM-EVO-053" "GM-EVO-054" "GM-EVO-055" "GM-EVO-056" "GM-EVO-057" "GM-EVO-058"
  "GM-EVO-059" "GM-EVO-060" "GM-EVO-061" "GM-EVO-062" "GM-EVO-063" "GM-EVO-064" "GM-EVO-065" "GM-EVO-166"
  "GM-EVO-167" "GM-EVO-168" "GM-EVO-169" "GM-EVO-170"]
theorem controls :
    code (coordinates ["r_proof", "r_cost"]) = "F-RWD-COORDINATE-FAILURE" ∧
    code (ground .counter "no-witness-found") = "F-RWD-EVIDENCE-TRANSFERRED" ∧
    code (version ["threshold"] false false) = "F-RWD-PROTOCOL-SELECTED" ∧
    code (aggregate ["producer", "checked"] "verified" false) = "F-RWD-STATUS-COLLAPSED" ∧
    code (numeric (.unknown "immature") (some 0) "immature") = "F-RWD-COERCED-DISPOSITION" ∧
    code (numeric (iv 1 3) (some 2) "") = "F-RWD-INTERVAL-COLLAPSED" ∧
    code (numeric (.exact 0) none "missing") = "F-RWD-ZERO-DEFAULTED" ∧
    code (evaluate false []) = "F-RWD-NOT-EVALUATED" ∧
    code (front true ["finite-fields", "real-line"] false "") = "F-RWD-SCOPE-MISMATCH" ∧
    code (front true [] false "optimal") = "F-RWD-AUTHORITY-LAUNDERED" ∧
    code (scalarize true true true []) = "F-RWD-SCALAR-ADMISSION" ∧
    code (scalarize true true false ["weights-after-outcomes"]) = "F-RWD-WEIGHTS-POST-HOC" ∧
    code (scalarize true true false ["delete-failed-cases"]) = "F-RWD-DENOMINATOR-MANIPULATED" ∧
    code (policy true false false false ["overlap-to-candidate"]) = "F-RWD-DOMINANCE-UNRESOLVED" ∧
    code (policy true true false false []) = "F-RWD-PROTOCOL-SELECTED" ∧
    code (tie "arrival-order" false) = "F-RWD-PROTOCOL-SELECTED" ∧
    code (globalClaim true false false false false) = "F-RWD-EFFECTIVITY-ASSUMED" ∧
    code (globalClaim false false false true false) = "F-RWD-CAUSAL-LANGUAGE" ∧
    code (defences true true true false true true true "") = "F-RWD-PROXY-DIVERGENCE" ∧
    code (defences true true false false true true true "cannot-be-gamed") = "F-RWD-AUTHORITY-LAUNDERED" ∧
    code (rewardSource .proof "elaborator-success" false) = "F-RWD-EVIDENCE-TRANSFERRED" ∧
    code (rewardSource .process "checked-step" true) = "F-RWD-STATUS-COLLAPSED" ∧
    code (rewardSource .counter "timeout" false) = "F-RWD-COERCED-DISPOSITION" ∧
    dominates [.proof] (fun _ => iv 2 3) (fun _ => iv 0 1) = .dominates ∧
    dominates [.proof] (fun _ => iv 1 3) (fun _ => iv 0 2) = .incomparable ∧
    dominates [.proof] (fun _ => .unknown "m") (fun _ => iv 0 1) = .unresolved ∧
    dominates [.cost] (fun _ => iv 0 1) (fun _ => iv 2 3) = .dominates := by decide +kernel

end GaiMua.Reward
