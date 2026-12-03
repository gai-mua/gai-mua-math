module

public import GaiMua.Core.Universe.Boundary
public import GaiMua.Core.Kernel.Context

/-!
# Chapter 45: TNRA, reasoning inside admitted worlds

* **Powers** (`[GM-TRE-021]`, `[GM-TRE-023]`). TNRA compiles, routes, executes, checks and reports; the six forbidden
  acts are refused; a task envelope grants no authority (`act_sound`).
* **Compilation and routing** (`[GM-TRE-022]`, `[GM-TRE-024]`, `[GM-TRE-025]`). A task compiles only when the compiled
  task keeps the request's quantifiers, hypotheses and relation strength, with no unresolved ambiguity and no
  unapproved approximation; the refusal names the condition (`compile_sound`). A routing assignment narrows the issued
  capabilities and budget; an independence requirement is not met by another instance of the producer.
* **Localization and local force** (`[GM-TRE-052]`, `[GM-TRE-053]`). A localization has a declared kind with its
  restriction, overlap and gluing data; on a site it is a covering family by L0. A fragment records its semantic and
  material boundaries apart. Exactness does not follow from finiteness, completeness from exactness, nor world
  completeness from completeness relative to a materialization profile.
* **Evidence** (`[GM-TRE-054]`). Computed is not proved, a candidate is not checked, a failure, timeout or exhausted
  search is no refutation and no proof; a result is read against the boundary of its run (`report_sound`).
* **Order and attempts** (`[GM-TRE-026]`, `[GM-TRE-027]`). In a plan, no recovery, transport, eligibility, status or
  publication node is an ancestor of the disposition, which itself follows execution and checking; only
  computed-input-only outputs feed recovery, transport or eligibility (`checkPlan_sound`). A change to any of the
  nine fields is a new attempt, never a retry (`classify_sound`).
* **Gluing** (`[GM-TRE-028]`–`[GM-TRE-042]`). The sixteen invariants are checked on the attempt record the kernel's
  result fills; each overstatement is refused with its clause named.
* **Transport, eligibility and recovery** (`[GM-TRE-043]`, `[GM-TRE-055]`, `[GM-TRE-056]`, `[GM-TRE-044]`). An empty
  loss column is not losslessness and an undeclared inverse is not available; transport takes only a `COMPUTED`
  result and creates a successor assertion keeping the source; TNRA returns eligibility inputs and never promotes; an
  invariant-only recovery is not the object.
-/

@[expose] public section

namespace GaiMua.Universe.Reasoning

open Check Identity Universe

/-! ## §45.1, §45.2 Powers, envelopes, compilation and routing -/

def permitted : List String := ["compile", "route", "execute", "check", "report"]
def forbiddenActs : List String :=
  ["alter-target", "establish-world", "issue-proof-authority", "promote-status", "authorize-publication",
   "score-as-evidence"]

@[gaimua_req "GM-TRE-021"]
def act (a : String) : J Unit :=
  req (permitted.contains a) "F-TNR-OVERREACH" "act"
    s!"TNRA may compile, route, execute, check and report; it may not {a}"

@[gaimua_req "GM-TRE-021"]
theorem act_sound (a : String) (h : act a = .ok ()) : a ∈ permitted ∧ a ∉ forbiddenActs := by
  have := List.contains_iff_mem.mp (req_ok h)
  refine ⟨this, fun hf => ?_⟩
  simp only [permitted, forbiddenActs, List.mem_cons, List.not_mem_nil, or_false] at this hf
  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- A task envelope requests work; it grants no execution, checking, status or publication authority. -/
@[gaimua_req "GM-TRE-023"]
def envelopeGrants (authority : String) : J Unit :=
  refuse "F-TNR-ENVELOPE-AUTHORITY" "envelope" s!"a task envelope grants no {authority} authority"

@[gaimua_req "GM-TRE-023"]
theorem envelope_grants_nothing (a : String) : envelopeGrants a ≠ .ok () := by simp [envelopeGrants, refuse]

/-- A task as requested and as compiled. -/
structure Task where
  quantifiers : List String
  hypotheses : List String
  relation : String
  ambiguous : Bool
  approximation : Option String
  deriving DecidableEq, Repr

/-- The five blocking conditions, each named in the refusal (§45.2). -/
@[gaimua_req "GM-TRE-022"]
def compile (request compiled : Task) (approved : List String) : J Unit := do
  req (!request.ambiguous && !compiled.ambiguous) "F-TNR-COMPILE-AMBIGUOUS" "unresolved-ambiguity"
    "unresolved ambiguity blocks compilation"
  req (compiled.quantifiers == request.quantifiers) "F-TNR-COMPILE-AMBIGUOUS" "changed-quantification"
    "changed quantification blocks compilation"
  req (request.hypotheses.all compiled.hypotheses.contains) "F-TNR-COMPILE-AMBIGUOUS" "omitted-hypotheses"
    "omitted hypotheses block compilation"
  req (compiled.relation == request.relation) "F-TNR-COMPILE-AMBIGUOUS" "changed-relation-strength"
    "changed relation strength blocks compilation"
  req (compiled.approximation.all approved.contains) "F-TNR-COMPILE-AMBIGUOUS" "unapproved-approximation"
    "an unapproved approximation blocks compilation; a task is never compiled approximately"

@[gaimua_req "GM-TRE-022"]
theorem compile_sound (r c : Task) (ap : List String) (h : compile r c ap = .ok ()) :
    c.quantifiers = r.quantifiers ∧ (∀ x ∈ r.hypotheses, x ∈ c.hypotheses) ∧ c.relation = r.relation ∧
      r.ambiguous = false ∧ (∀ a, c.approximation = some a → a ∈ ap) := by
  unfold compile at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨h2, h⟩ := req_bind_ok h
  obtain ⟨h3, h⟩ := req_bind_ok h
  obtain ⟨h4, h⟩ := req_bind_ok h
  have h5 := req_ok h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at h1 h2 h3 h4
  refine ⟨h2, h3, h4, h1.1, fun a ha => ?_⟩
  rw [ha] at h5
  simpa using h5

/-- A routing assignment narrows the issued capabilities and budget. -/
@[gaimua_req "GM-TRE-024"]
def assign (issuedCaps : List String) (issuedBudget : Nat) (caps : List String) (budget : Nat) : J Unit :=
  req (caps.all issuedCaps.contains && budget ≤ issuedBudget) "F-TNR-BUDGET-BROADENED" "assignment"
    "a routing assignment may narrow but never broaden an issued capability or budget"

@[gaimua_req "GM-TRE-024"]
theorem assign_sound (ic : List String) (ib : Nat) (c : List String) (b : Nat) (h : assign ic ib c b = .ok ()) :
    (∀ x ∈ c, x ∈ ic) ∧ b ≤ ib := by
  have := req_ok h
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq] at this
  exact this

/-- An independent check: another component, not another instance of the producer. -/
@[gaimua_req "GM-TRE-025"]
def independentCheck (producer checker : String × String) : J Unit :=
  req (producer.1 != checker.1) "F-TNR-INDEPENDENCE-BY-IDENTITY" "checker"
    "a second instance of the producer does not satisfy an independence requirement"

/-! ## §45.3 Localization and local force -/

inductive LocKind where
  | affineCover | siteFamily | degreeWindow | graphPartition
  deriving DecidableEq, Repr

def LocKind.ofTag? : String → Option LocKind
  | "affine-open-cover" => some .affineCover | "site-family" => some .siteFamily
  | "degree-window" => some .degreeWindow | "graph-partition" => some .graphPartition | _ => none

structure Localization where
  kind : Option LocKind
  restriction : String
  overlap : String
  gluing : String
  context : List Nat
  parts : List (List Nat)
  siteContexts : List (List Nat)
  deriving DecidableEq, Repr

@[gaimua_req "GM-TRE-052"]
def checkLocalization (l : Localization) : J LocKind :=
  match l.kind with
  | none => refuse "F-TNR-UNTYPED-SPLIT" "kind" "a task is not split into untyped parts"
  | some k =>
    if l.restriction.isEmpty || l.overlap.isEmpty || l.gluing.isEmpty then
      refuse "F-TNR-UNTYPED-SPLIT" "kind" "a localization carries its restriction maps, overlap semantics and gluing"
    else if k == .siteFamily && !(Context.covers l.context l.parts && l.parts.all l.siteContexts.contains) then
      refuse "F-TNR-UNTYPED-SPLIT" "parts" "a family in a site is a covering family of the site (L0)"
    else .ok k

@[gaimua_req "GM-TRE-052"]
theorem checkLocalization_sound (l : Localization) (k : LocKind) (h : checkLocalization l = .ok k) :
    l.kind = some k ∧ (k = .siteFamily → Context.covers l.context l.parts = true) := by
  unfold checkLocalization at h
  cases hk : l.kind with
  | none => simp [hk, refuse] at h
  | some k' =>
    simp only [hk] at h
    split at h
    · simp [refuse] at h
    · split at h
      · simp [refuse] at h
      · rename_i h2
        cases h
        refine ⟨rfl, fun hs => ?_⟩
        subst hs
        simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff] at h2
        cases hc : Context.covers l.context l.parts
        · simp_all
        · rfl

/-- A materialized fragment records its semantic and its material boundary, separately. -/
@[gaimua_req "GM-TRE-052"]
def checkFragment (semantic material : Option String) : J Unit :=
  match semantic, material with
  | some s, some m => req (!s.isEmpty && !m.isEmpty && s != m) "F-TNR-UNTYPED-SPLIT" "boundaries"
      "a fragment records one boundary for meaning and another for representation"
  | _, _ => refuse "F-TNR-UNTYPED-SPLIT" "boundaries" "a fragment has a semantic and a material boundary"

/-- The force of a local result: exactness, completeness or world completeness, each from its own evidence. -/
@[gaimua_req "GM-TRE-053"]
def localForce (claim basis : String) : J Unit :=
  req (match claim with
    | "local" => true
    | "exact" => basis == "exact-check"
    | "complete-relative-to-profile" => basis == "coverage-check"
    | _ => false) "F-TNR-LOCAL-OVERREACH" "claim"
    s!"{claim} does not follow from {basis}: no exactness from finiteness, no completeness from exactness, no world completeness from a materialization profile"

/-! ## §45.4 Evidence -/

inductive ResultKind where
  | computed | candidate | checkedProof | failure | timeout | exhaustedProofSearch | exhaustedCounterexampleSearch
  | checkedCounterexample
  deriving DecidableEq, Repr

def ResultKind.ofTag? (s : String) : Option ResultKind :=
  [("computed", ResultKind.computed), ("candidate", .candidate), ("checked-proof", .checkedProof), ("failure", .failure),
   ("timeout", .timeout), ("exhausted-proof-search", .exhaustedProofSearch),
   ("exhausted-counterexample-search", .exhaustedCounterexampleSearch),
   ("checked-counterexample", .checkedCounterexample)].lookup s

/-- What a result may be reported as. -/
def reportable : ResultKind → List String
  | .computed => ["computed"]
  | .candidate => ["candidate"]
  | .checkedProof => ["proved", "computed"]
  | .checkedCounterexample => ["refuted", "computed"]
  | .failure | .timeout | .exhaustedProofSearch | .exhaustedCounterexampleSearch => ["no-mathematical-effect"]

@[gaimua_req "GM-TRE-054"]
def report (k : ResultKind) (runBoundary reportBoundary as_ : String) : J Unit := do
  req (runBoundary == reportBoundary) "F-TNR-EVIDENCE-COLLAPSED" "boundary"
    "a result is interpreted only against the immutable task boundary of its run"
  req ((reportable k).contains as_) "F-TNR-EVIDENCE-COLLAPSED" "report"
    s!"this result cannot be reported as {as_}: computed is not proved, a candidate is not checked, a failure is not a refutation"

@[gaimua_req "GM-TRE-054"]
theorem report_sound (k : ResultKind) (b b' a : String) (h : report k b b' a = .ok ()) :
    b = b' ∧ (a = "proved" → k = .checkedProof) ∧ (a = "refuted" → k = .checkedCounterexample) := by
  unfold report at h
  obtain ⟨h1, h2⟩ := req_bind_ok h
  have h2 := List.contains_iff_mem.mp (req_ok h2)
  refine ⟨by simpa using h1, fun ha => ?_, fun ha => ?_⟩ <;> (subst ha; cases k <;> simp_all [reportable])

/-! ## §45.5 Order and attempts -/

def postDisposition : List String := ["recovery", "transport", "eligibility", "status", "publication"]

/-- A plan: nodes with kinds, and edges `(from, to)`. -/
structure Plan where
  nodes : List (Nat × String)
  edges : List (Nat × Nat)
  inputs : List (Nat × String)
  deriving DecidableEq, Repr

def kindOf (p : Plan) (n : Nat) : String := (p.nodes.lookup n).getD ""

/-- The ancestors of a node, by `k` rounds of backward reachability. -/
def ancestors (p : Plan) : Nat → List Nat → List Nat
  | 0, acc => acc
  | k + 1, acc => ancestors p k (acc ++ (p.edges.filter fun (a, b) => acc.contains b && !acc.contains a).map (·.1))

def dispositionNode (p : Plan) : Option Nat := (p.nodes.find? (·.2 == "disposition")).map (·.1)

@[gaimua_req "GM-TRE-026"]
def checkPlan (p : Plan) : J Unit :=
  match dispositionNode p with
  | none => refuse "F-TNR-ORDER-VIOLATED" "disposition" "a plan takes its disposition after execution and checking"
  | some d =>
    let pre := ancestors p (p.nodes.length + 1) [d]
    if pre.any (fun n => postDisposition.contains (kindOf p n)) then
      refuse "F-TNR-ORDER-VIOLATED" "plan" "no recovery, transport, eligibility, status or publication node precedes disposition"
    else if !(pre.any (kindOf p · == "execute") && pre.any (kindOf p · == "check")) then
      refuse "F-TNR-ORDER-VIOLATED" "plan" "execution and checking precede disposition"
    else if !(p.inputs.all fun (n, tag) => !["recovery", "transport", "eligibility"].contains (kindOf p n) ||
        tag == "COMPUTED_INPUT_ONLY") then
      refuse "F-TNR-ORDER-VIOLATED" "inputs" "only COMPUTED_INPUT_ONLY can feed recovery, transport or eligibility"
    else .ok ()

@[gaimua_req "GM-TRE-026"]
theorem checkPlan_sound (p : Plan) (h : checkPlan p = .ok ()) :
    ∃ d, dispositionNode p = some d ∧
      ∀ n ∈ ancestors p (p.nodes.length + 1) [d], postDisposition.contains (kindOf p n) = false := by
  unfold checkPlan at h
  cases hd : dispositionNode p with
  | none => simp [hd, refuse] at h
  | some d =>
    simp only [hd] at h
    refine ⟨d, rfl, fun n hn => ?_⟩
    split at h
    · simp [refuse] at h
    · rename_i hany
      simp only [Bool.not_eq_true, List.any_eq_false] at hany
      simpa using hany n hn

/-- The nine fields whose change makes a new attempt (§45.5). -/
structure AttemptFields where
  target : String
  assumptions : String
  world : String
  relation : String
  scope : String
  route : String
  materialisation : String
  checks : String
  policy : String
  deriving DecidableEq, Repr

/-- Classify a second attempt: a retry only when none of the nine fields changed. -/
@[gaimua_req "GM-TRE-027"]
def classify (prev next : AttemptFields) (asRetry : Bool) : J String :=
  if prev == next then .ok (if asRetry then "Retry" else "NewAttempt")
  else if asRetry then refuse "F-TNR-CHANGE-AS-RETRY" "classification"
    "a change to target, assumptions, world, relation, scope, route, materialisation, checks or policy is a new attempt"
  else .ok "NewAttempt"

@[gaimua_req "GM-TRE-027"]
theorem classify_sound (a b : AttemptFields) (r : Bool) (c : String) (h : classify a b r = .ok c) (hc : c = "Retry") :
    a = b := by
  unfold classify at h
  split at h
  · rename_i he; exact beq_iff_eq.mp he
  · split at h
    · simp [refuse] at h
    · cases h; simp at hc

/-! ## §45.6 Gluing and descent: the sixteen invariants -/

/-- The record of a gluing attempt, as the kernel's result fills it. -/
structure Attempt where
  charts : List String
  rejected : List String
  summaryRejected : List String
  unmaterialised : List String
  comparedAll : Bool
  horizon : Nat
  obstructions : List String
  constructor_ : String
  reproduction : String
  cover : String
  deriving DecidableEq, Repr

/-- A claim drawn from an attempt. -/
inductive Claim where
  | coverEffective
  | summaryOmits (section_ : String)
  | unmaterialisedEmpty (overlap : String)
  | restrictionMutates
  | verifiedBeyond (n : Nat)
  | obstructionsAfter (later : List String)
  | packageGlobal
  | failureNonexistence
  | certified
  | approvedBy (who : String)
  | certificateBeyond (n : Nat)
  | fromDisplayText
  | reproducible
  | coarserGlues (refinement : String)
  | proseDescent (witnesses : Nat)
  deriving DecidableEq, Repr

/-- Each invariant of §45.6 decides the claim that would overstate it; the refusal names the clause. -/
@[gaimua_req "GM-TRE-028" "GM-TRE-029" "GM-TRE-030" "GM-TRE-031" "GM-TRE-032" "GM-TRE-033" "GM-TRE-034" "GM-TRE-035"
  "GM-TRE-036" "GM-TRE-037" "GM-TRE-038" "GM-TRE-039" "GM-TRE-040" "GM-TRE-041" "GM-TRE-042"]
def assess (a : Attempt) : Claim → J Unit
  | .coverEffective => refuse "F-TNR-EFFECTIVITY-ASSERTED" "GM-TRE-028"
      "admission of a cover asserts no effectivity for the coefficient system"
  | .summaryOmits s => req (!a.rejected.contains s || a.summaryRejected.contains s) "F-TNR-SECTION-DISAPPEARED"
      "GM-TRE-029" s!"the rejected section {s} appears in the attempt summary"
  | .unmaterialisedEmpty o => req (!a.unmaterialised.contains o) "F-TNR-UNMATERIALISED-AS-EMPTY" "GM-TRE-030"
      s!"the overlap {o} was not materialised; it is not empty"
  | .restrictionMutates => refuse "F-TNR-SOURCE-MUTATED" "GM-TRE-031" "restriction does not mutate the source section"
  | .verifiedBeyond n => req (n ≤ a.horizon) "F-TNR-HORIZON-EXCEEDED" "GM-TRE-032"
      s!"verification stops at the declared horizon {a.horizon}"
  | .obstructionsAfter later => req (a.obstructions.all later.contains) "F-TNR-OBSTRUCTION-OVERWRITTEN" "GM-TRE-033"
      "an obstruction is not overwritten by a later success"
  | .packageGlobal => refuse "F-TNR-PACKAGE-AS-GLOBAL" "GM-TRE-034" "a validated descent package is not a global assembly"
  | .failureNonexistence => refuse "F-TNR-FAILURE-AS-NONEXISTENCE" "GM-TRE-035"
      "backend failure does not establish the nonexistence of a global object"
  | .certified => req a.comparedAll "F-TNR-UNCERTIFIED-CONSTRUCTION" "GM-TRE-036"
      "construction without comparison success remains uncertified"
  | .approvedBy w => req (w != a.constructor_ && independent w) "F-TNR-SELF-APPROVED" "GM-TRE-037"
      "the primary constructor does not approve its own unresolved result"
  | .certificateBeyond n => req (n ≤ a.horizon) "F-TNR-HORIZON-EXCEEDED" "GM-TRE-038"
      "certificate language does not exceed the verified fragment"
  | .fromDisplayText => refuse "F-TNR-DISPLAY-TEXT" "GM-TRE-039" "a result is never reconstructed from display text"
  | .reproducible => req (!a.reproduction.isEmpty) "F-TNR-ATTEMPT-UNREPRODUCIBLE" "GM-TRE-040"
      "the original attempt remains reproducible"
  | .coarserGlues r => req (r == a.cover) "F-TNR-REFINEMENT-PROMOTED" "GM-TRE-041"
      s!"success on the refinement {r} is not success on the coarser cover {a.cover}"
  | .proseDescent w => req (w > 0) "F-TNR-PROSE-AS-DESCENT" "GM-TRE-042"
      "a natural-language output carries no descent status without structured witnesses"

/-- The refusals that hold whatever the attempt. -/
@[gaimua_req "GM-TRE-028" "GM-TRE-031" "GM-TRE-034" "GM-TRE-035" "GM-TRE-039"]
theorem assess_always_refused (a : Attempt) :
    assess a .coverEffective ≠ .ok () ∧ assess a .restrictionMutates ≠ .ok () ∧ assess a .packageGlobal ≠ .ok () ∧
      assess a .failureNonexistence ≠ .ok () ∧ assess a .fromDisplayText ≠ .ok () := by
  simp [assess, refuse]

/-- An accepted claim stays within the attempt: obstructions are kept, the horizon bounds verification and
certificates, success is not promoted to the coarser cover, and the approver is not the constructor. -/
@[gaimua_req "GM-TRE-032" "GM-TRE-033" "GM-TRE-037" "GM-TRE-038" "GM-TRE-041"]
theorem assess_sound (a : Attempt) :
    (∀ n, assess a (.verifiedBeyond n) = .ok () → n ≤ a.horizon) ∧
    (∀ l, assess a (.obstructionsAfter l) = .ok () → ∀ o ∈ a.obstructions, o ∈ l) ∧
    (∀ r, assess a (.coarserGlues r) = .ok () → r = a.cover) ∧
    (∀ w, assess a (.approvedBy w) = .ok () → w ≠ a.constructor_) := by
  refine ⟨fun n h => ?_, fun l h o ho => ?_, fun r h => ?_, fun w h => ?_⟩
  · simpa [assess] using req_ok h
  · exact List.contains_iff_mem.mp (List.all_eq_true.mp (req_ok h) o ho)
  · simpa [assess] using req_ok h
  · have := req_ok h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    exact this.1

/-! ## §45.7–§45.9 Transport, eligibility, recovery -/

/-- An empty loss column is unknown loss, never losslessness; a use of an inverse needs a declared one. -/
@[gaimua_req "GM-TRE-043"]
def claimLossless (lossDeclaredNone : Bool) (witness : String) : J Unit :=
  req (lossDeclaredNone && !witness.isEmpty) "F-TNR-LOSSLESS-BY-SILENCE" "loss"
    "no known loss is not evidence of losslessness"

@[gaimua_req "GM-TRE-043"]
def useInverse (declared : Bool) : J Unit :=
  req declared "F-TNR-LOSSLESS-BY-SILENCE" "inverse" "a missing inverse is never inferred"

/-- A result to be transported, and the successor assertion transport creates. -/
structure Assertion where
  id : String
  world : String
  disposition : String
  provenance : List String
  deriving DecidableEq, Repr

@[gaimua_req "GM-TRE-055"]
def transport (src : Assertion) (mapDirected : Bool) (preservation : String) (target : String) (newId : String) :
    J Assertion := do
  req (src.disposition == "COMPUTED") "F-TNR-TRANSPORT-REWRITES" "disposition" "only a COMPUTED result enters transport"
  req (mapDirected && !preservation.isEmpty) "F-TNR-TRANSPORT-REWRITES" "map"
    "transport runs along a directed, typed world map with its preservation evidence"
  req (newId != src.id && target != src.world && !newId.isEmpty) "F-TNR-TRANSPORT-REWRITES" "assertion"
    "transport creates a successor assertion in the target world; it never relabels the source"
  .ok ⟨newId, target, "COMPUTED", src.provenance ++ [src.id]⟩

/-- Transport takes only a computed result and returns a new assertion in the target world that keeps the source in
its provenance; the source itself is untouched (it is an input, not an output). -/
@[gaimua_req "GM-TRE-055"]
theorem transport_sound (s : Assertion) (d : Bool) (p t n : String) (r : Assertion) (h : transport s d p t n = .ok r) :
    s.disposition = "COMPUTED" ∧ r.id ≠ s.id ∧ r.world = t ∧ s.id ∈ r.provenance := by
  unfold transport at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨_, h⟩ := req_bind_ok h
  obtain ⟨h3, h⟩ := req_bind_ok h
  cases h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h3
  exact ⟨by simpa using h1, fun e => h3.1.1 e, rfl, by simp⟩

/-- TNRA returns eligibility inputs to TRE; a promotion or eligibility request issued by TNRA is refused. -/
@[gaimua_req "GM-TRE-056"]
def eligibility (issuer act_ : String) : J Unit :=
  req (act_ == "return-eligibility-inputs" || (issuer == "TRE" && act_ == "submit-eligibility-request"))
    "F-TNR-SELF-ELIGIBILITY" "act" s!"{issuer} may not {act_}: TNRA never promotes and never requests eligibility"

@[gaimua_req "GM-TRE-056"]
theorem eligibility_sound (i a : String) (h : eligibility i a = .ok ()) : a = "submit-eligibility-request" → i = "TRE" := by
  intro ha
  subst ha
  have := req_ok h
  simpa using this

/-- An invariant-only recovery is consumed only where the recovered invariants suffice. -/
@[gaimua_req "GM-TRE-044"]
def consumeRecovery (recovered : List String) (required : String) : J Unit :=
  req (required != "object" && recovered.contains required) "F-TNR-INVARIANT-AS-OBJECT" "recovery"
    "invariant-only recovery states that selected invariants were recovered; it does not recover the object"

end GaiMua.Universe.Reasoning
