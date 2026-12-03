module

public import GaiMua.Core.Universe.Boundary
public import GaiMua.Core.Bytes.Sha256

/-!
# Chapter 55: the coupled rising-sea cycle

* **Acyclic authority** (`[GM-GML-120]`, `[GM-GML-121]`). A manifest's rank function strictly increases along the
  judgment relation; then the relation has no directed cycle (`rank_acyclic`). The witness is checked, not asserted
  (`checkRank`). Aggregation, agreement, majority, benchmarks and stability supply no edge.
* **The frozen manifest and the typed transfer** (`[GM-GML-122]`–`[GM-GML-125]`). The subjects are disjoint tagged
  variants (`Subject`); a world reference is not consumed where a language reference is expected
  (`consume_kind`). Stale or missing evidence fails closed; a consumer default repairs nothing; a return flow is a
  new transfer whose disposition is its own (`returnDisposition`); a completion has no world or language effect.
* **Non-circular acceptance** (`[GM-GML-126]`–`[GM-GML-128]`), **structure to language** (`[GM-GML-129]`–
  `[GM-GML-131]`).
* **The causal firewall** (`[GM-GML-132]`–`[GM-GML-134]`). A deficit carries an independent judgment in one of seven
  classes; an outage has no mathematical effect on its own; a world probe is requested only through the whole chain
  (`requestProbe`, sound by `requestProbe_sound`).
* **Freeze and intervention** (`[GM-GML-135]`–`[GM-GML-138]`). Target identity is a digest of the statement bytes,
  binders, quantifiers and assumptions (`targetId`), so an altered target is a different target.
* **The campaign** (`[GM-GML-139]`, `[GM-GML-140]`). An exit needs forward closure, no open descendant, and an
  argument whose premises do not reach the declaration of closure (`checkExit`, `checkExit_sound`).
-/

@[expose] public section

namespace GaiMua.Language.Cycle

open Check Identity Universe

/-! ## §55.1 Acyclic authority -/

/-- A judgment edge: the role `src` may judge an artifact produced under `tgt`'s output, ranked below. -/
structure JEdge where
  src : String
  tgt : String
  deriving DecidableEq, Repr

def rankOf (rank : List (String × Nat)) (r : String) : Option Nat := rank.lookup r

/-- The rank witness of `[GM-GML-120]`: every role on an edge is ranked, and rank strictly increases. -/
def rankWitness (rank : List (String × Nat)) (es : List JEdge) : Bool :=
  es.all fun e => match rankOf rank e.src, rankOf rank e.tgt with
    | some a, some b => decide (a < b)
    | _, _ => false

/-- A directed path along the edges. -/
inductive Path (es : List JEdge) : String → String → Prop
  | edge {a b : String} : JEdge.mk a b ∈ es → Path es a b
  | cons {a b c : String} : JEdge.mk a b ∈ es → Path es b c → Path es a c

theorem path_rank {rank : List (String × Nat)} {es : List JEdge} (hw : rankWitness rank es = true) :
    ∀ {a c : String}, Path es a c → ∃ x y, rankOf rank a = some x ∧ rankOf rank c = some y ∧ x < y := by
  have hstep : ∀ {a b : String}, JEdge.mk a b ∈ es → ∃ x y, rankOf rank a = some x ∧ rankOf rank b = some y ∧ x < y := by
    intro a b he
    have := List.all_eq_true.mp hw _ he
    simp only at this
    split at this
    · rename_i x y hx hy; exact ⟨x, y, hx, hy, by simpa using this⟩
    · cases this
  intro a c hp
  induction hp with
  | edge he => exact hstep he
  | cons he _ ih =>
    obtain ⟨x, y, hx, hy, hxy⟩ := hstep he
    obtain ⟨y', z, hy', hz, hyz⟩ := ih
    rw [hy] at hy'; cases hy'
    exact ⟨x, z, hx, hz, Nat.lt_trans hxy hyz⟩

/-- A strictly increasing rank is a finite acyclicity witness: the judgment graph has no directed cycle. -/
@[gaimua_req "GM-GML-120"]
theorem rank_acyclic {rank : List (String × Nat)} {es : List JEdge} (hw : rankWitness rank es = true) (a : String) :
    ¬ Path es a a := by
  intro hp
  obtain ⟨x, y, hx, hy, hxy⟩ := path_rank hw hp
  rw [hx] at hy; cases hy
  exact Nat.lt_irrefl _ hxy

@[gaimua_req "GM-GML-120"]
def checkRank (rank : List (String × Nat)) (es : List JEdge) : J Unit :=
  req (rankWitness rank es) "F-CYC-AUTHORITY-CYCLE" "rank_function"
    "the rank function strictly increases along every judgment edge; it is an acyclicity witness, not prestige"

/-- The three chains declared as minima (§55.1). -/
def minimalChains : List (List String) :=
  [["world_producer", "boundary_validator", "use_activation"], ["language_producer", "semantic_validator", "use_activation"],
   ["producer", "proof_receipt_issuer", "status_authority", "publication_authority"],
   ["coordination_detector", "freeze_requester", "freeze_authoriser", "freeze_executor"]]

def chainEdges : List String → List JEdge
  | a :: b :: rest => ⟨a, b⟩ :: chainEdges (b :: rest)
  | _ => []

@[gaimua_req "GM-GML-120"]
def checkChains (rank : List (String × Nat)) : J Unit :=
  req (minimalChains.all fun c => rankWitness rank (chainEdges c)) "F-CYC-AUTHORITY-CYCLE" "rank_function"
    "the declared minimal chains rank producers below validators below activation, and detection below freeze execution"

def aggregationBases : List String :=
  ["aggregation", "producer_agreement", "repeated_confirmation", "majority_vote", "benchmark_success", "cycle_stability"]

/-- `[GM-GML-121]`: a role acts on another's output only along a declared edge. -/
@[gaimua_req "GM-GML-121"]
def claimAuthority (es : List JEdge) (role subject basis : String) : J Unit := do
  req (!aggregationBases.contains basis) "F-CYC-AGGREGATED-AUTHORITY" "basis" s!"{basis} supplies no authority edge"
  req (es.contains ⟨role, subject⟩) "F-CYC-AGGREGATED-AUTHORITY" "edge"
    s!"no judgment edge from {role} to {subject}"

/-! ## §55.2 The frozen manifest and the typed transfer -/

def manifestFields : List String :=
  ["world_snapshot", "language_snapshot", "objective", "protected_residuals", "budget", "admitted_treaties",
   "authority_assignments", "rank_function", "semantic_projection", "budget_projection", "stop_conditions"]

/-- `[GM-GML-122]`. -/
@[gaimua_req "GM-GML-122"]
def checkManifest (frozenAt firstTransfer : Nat) (fields : List String) (amended : List String) : J Unit := do
  req (frozenAt < firstTransfer) "F-CYC-MANIFEST-UNFROZEN" "frozen_at" "the manifest is frozen before the first transfer"
  req (manifestFields.all fields.contains) "F-CYC-MANIFEST-UNFROZEN" "fields"
    s!"the manifest binds {manifestFields}; a later result supplies no missing field"
  req amended.isEmpty "F-CYC-MANIFEST-UNFROZEN" "amended" "no manifest field or stop condition is altered after freezing"

/-- The two subject kinds, disjoint. -/
inductive Subject where
  | world (ref : String)
  | language (ref : String)
  deriving DecidableEq, Repr

inductive SubjectKind where
  | world | language
  deriving DecidableEq, Repr

def Subject.kind : Subject → SubjectKind
  | .world _ => .world
  | .language _ => .language

/-- Consume a subject where a kind is expected. -/
def consume (expected : SubjectKind) (s : Subject) : Option String :=
  match expected, s with
  | .world, .world r => some r
  | .language, .language r => some r
  | _, _ => none

@[gaimua_req "GM-GML-123"]
theorem consume_kind {k : SubjectKind} {s : Subject} {r : String} (h : consume k s = some r) : s.kind = k := by
  cases k <;> cases s <;> simp_all [consume, Subject.kind]

inductive Direction where
  | worldToLanguage | languageToWorld
  deriving DecidableEq, Repr

structure Envelope where
  id : String
  direction : Direction
  producer : Subject
  consumer : Subject
  epochsFresh : Bool
  closure : String
  idempotency : String
  manifest : String
  deriving DecidableEq, Repr

/-- `[GM-GML-123]`: both subjects in their variants and the exact direction. -/
@[gaimua_req "GM-GML-123"]
def checkEnvelope (e : Envelope) (dispositionConcerns : String) : J Unit := do
  let (pk, ck) := match e.direction with
    | .worldToLanguage => (SubjectKind.world, SubjectKind.language)
    | .languageToWorld => (SubjectKind.language, SubjectKind.world)
  req (e.producer.kind == pk && e.consumer.kind == ck) "F-CYC-SUBJECT-KIND" "subjects"
    "the producer and consumer subjects are the tagged variants the direction names"
  req (dispositionConcerns == "transfer_eligibility") "F-CYC-SUBJECT-KIND" "disposition"
    "a boundary disposition concerns transfer eligibility only"

/-- `[GM-GML-124]`: stale or missing evidence fails closed; consumer defaults repair nothing. -/
@[gaimua_req "GM-GML-124"]
def checkEvidence (e : Envelope) (omittedProducerFields consumerFilled : List String) : J Unit := do
  req (e.epochsFresh && !e.closure.isEmpty && !e.manifest.isEmpty && !e.idempotency.isEmpty) "F-CYC-STALE-FAILS-OPEN"
    "epochs" "missing or stale epoch, closure, capability or manifest evidence fails closed"
  req (omittedProducerFields.all (!consumerFilled.contains ·)) "F-CYC-CONSUMER-REPAIR" "fields"
    "a consumer default does not repair an omitted producer field"

/-- `[GM-GML-125]`: a return flow is judged by its own disposition. -/
@[gaimua_req "GM-GML-125"]
def returnDisposition (forward ret : Envelope) (dispositionFor : String) : J Unit := do
  req (forward.direction == .worldToLanguage && ret.direction == .languageToWorld) "F-CYC-RETURN-UNJUDGED" "direction"
    "a return flow is a transfer in the reverse direction"
  req (ret.id != forward.id && dispositionFor == ret.id) "F-CYC-RETURN-UNJUDGED" "disposition"
    "a return flow is a new transfer with its own disposition; the forward disposition does not cover it"

def forbiddenCompletionEffects : List String := ["activate", "prove", "promote", "publish", "mutate_world", "mutate_language"]

@[gaimua_req "GM-GML-125"]
def completeTransfer (effect : String) : J Unit :=
  req (!forbiddenCompletionEffects.contains effect) "F-CYC-TRANSFER-ACTIVATES" "effect"
    s!"a transfer completion does not {effect} a world or a language"

/-! ## §55.3 Non-circular acceptance -/

/-- `[GM-GML-126]`. -/
@[gaimua_req "GM-GML-126"]
def resolveSubject (registry : List String) (s : Subject) (basis : String) : J Unit := do
  req (basis == "own_registry") "F-CYC-SELF-RESOLVING" "basis" s!"{basis} is not a registry; transfer success is no evidence"
  let r := match s with | .world r | .language r => r
  req (registry.contains r) "F-CYC-SELF-RESOLVING" "subject" s!"{r} is not in its registry"

/-- `[GM-GML-127]`. -/
@[gaimua_req "GM-GML-127"]
def validatorAuthority (source : String) (grant : Bool) : J Unit :=
  req (source == "external_authority_context" && grant) "F-CYC-VALIDATOR-NOMINATED" "validator"
    "the boundary validator's authority comes from an external authority context and a capability grant"

/-- `[GM-GML-128]`. -/
@[gaimua_req "GM-GML-128"]
def claimFromAgreement (basis claim : String) : J Unit :=
  req (!(basis == "other_system_accepted" && ["admissible", "adequate", "status"].contains claim))
    "F-CYC-MUTUAL-APPROVAL" "basis" s!"agreement between the two systems does not make a subject {claim}"

/-! ## §55.4 Structure to language -/

/-- `[GM-GML-129]`. -/
@[gaimua_req "GM-GML-129"]
def reportProfiles (profiles : List String) (composedBy : List String) : J Unit := do
  req (["information", "preservation", "loss"].all profiles.contains) "F-CYC-PROFILES-MERGED" "profiles"
    "a compilation reports its information, preservation and loss profiles separately"
  req (composedBy.eraseDups.length == 3) "F-CYC-PROFILES-MERGED" "laws"
    "the three profiles compose by three different laws"

def stages : List String := ["motif_dossier", "syntax_candidate", "elaboration", "canonicalisation", "fragment_acceptance"]

/-- `[GM-GML-130]`. -/
@[gaimua_req "GM-GML-130"]
def citeVerdict (fromStage forStage : String) : J Unit :=
  req (fromStage == forStage && stages.contains forStage) "F-CYC-STAGE-CARRIED" "stage"
    s!"a {fromStage} verdict does not answer the {forStage} question"

/-- `[GM-GML-131]`. -/
@[gaimua_req "GM-GML-131"]
def projectFragment (accepted : Bool) (activates : Bool) : J Unit := do
  req accepted "F-CYC-ACCEPTANCE-AS-ACTIVATION" "fragment" "only an accepted fragment is projected"
  req (!activates) "F-CYC-ACCEPTANCE-AS-ACTIVATION" "activation" "an accepted fragment is projected without activation"

/-! ## §55.5 The causal firewall -/

inductive CausalClass where
  | languageDesign | worldBinding | treaty | operational | expressivity | mixed | indeterminate
  deriving DecidableEq, Repr

def CausalClass.ofTag? : String → Option CausalClass
  | "LanguageDesignDefect" => some .languageDesign
  | "WorldBindingDefect" => some .worldBinding
  | "TreatyDefect" => some .treaty
  | "OperationalFailure" => some .operational
  | "ExpressivityPressure" => some .expressivity
  | "Mixed" => some .mixed
  | "Indeterminate" => some .indeterminate
  | _ => none

structure Judgment where
  cls : CausalClass
  evidence : List String
  excluded : List String
  confounders : List String
  effect : String
  reviewerPrincipal : String
  proposerPrincipal : String
  deriving DecidableEq, Repr

/-- `[GM-GML-132]`, `[GM-GML-133]`. -/
@[gaimua_req "GM-GML-132" "GM-GML-133"]
def checkCausal (j : Judgment) (independentEvidence : Bool) (overriddenBy : Option String) : J Unit := do
  req (j.reviewerPrincipal != j.proposerPrincipal && !j.reviewerPrincipal.isEmpty) "F-CYC-SELF-CAUSAL" "reviewer"
    "the causal reviewer is independent of the proposer over the controlling principal graph"
  req (!j.evidence.isEmpty) "F-CYC-SELF-CAUSAL" "evidence" "a causal judgment cites its evidence, negative and null results included"
  req (j.cls != .operational || j.effect == "none" || independentEvidence) "F-CYC-OUTAGE-AS-MATHEMATICS" "effect"
    "an operational failure has no mathematical effect on the outage alone"
  req (j.cls != .indeterminate || overriddenBy.isNone) "F-CYC-INDETERMINATE-OVERRIDDEN" "class"
    "an indeterminate classification is not replaced by a preferred proposal"

/-- The threaded route of §55.5: deficit, return envelope, accepted disposition, feedback, then the probe. -/
structure Chain where
  deficit : Option (String × Judgment)
  returnEnvelope : Option Envelope
  disposition : Option (String × String × Bool)
  feedback : Option String
  target : String
  currentTarget : String
  deriving DecidableEq, Repr

def noDisposition : String := "the return transfer has an accepted boundary disposition"

/-- `[GM-GML-134]`. -/
@[gaimua_req "GM-GML-134"]
def requestProbe (c : Chain) : J Unit := do
  let some (deficitId, j) := c.deficit | refuse "F-CYC-PROBE-UNTHREADED" "deficit" "a probe begins from a namespaced deficit"
  let some env := c.returnEnvelope | refuse "F-CYC-PROBE-UNTHREADED" "envelope" "the deficit crosses in a return envelope"
  req (env.direction == .languageToWorld) "F-CYC-PROBE-UNTHREADED" "envelope" "the envelope is in the return direction"
  let some (dispFor, dispState, fresh) := c.disposition | refuse "F-CYC-PROBE-UNTHREADED" "disposition" noDisposition
  req (dispFor == env.id && dispState == "eligible") "F-CYC-PROBE-UNTHREADED" "disposition"
    "the disposition is the return transfer's own and accepted"
  req fresh "F-CYC-PROBE-UNTHREADED" "disposition" "the disposition is not stale"
  let some fb := c.feedback | refuse "F-CYC-PROBE-UNTHREADED" "feedback" "a feedback observation precedes the probe"
  req (fb == deficitId) "F-CYC-PROBE-UNTHREADED" "feedback" "the feedback observation cites the deficit"
  req (c.target == c.currentTarget) "F-CYC-PROBE-UNTHREADED" "target" "the target has not changed"
  req (j.cls == .expressivity) "F-CYC-PROBE-UNTHREADED" "class"
    "only expressivity pressure supports world pressure, and it authorises a question, not an answer"

/-- A requested probe has the whole chain, with an expressivity-pressure judgment and an accepted return disposition. -/
@[gaimua_req "GM-GML-134"]
theorem requestProbe_sound {c : Chain} (h : requestProbe c = .ok ()) :
    ∃ d j env fb, c.deficit = some (d, j) ∧ j.cls = .expressivity ∧ c.returnEnvelope = some env ∧
      env.direction = .languageToWorld ∧ c.disposition = some (env.id, "eligible", true) ∧ c.feedback = some fb ∧
      fb = d ∧ c.target = c.currentTarget := by
  unfold requestProbe at h
  rcases hd : c.deficit with _ | ⟨d, j⟩ <;> rw [hd] at h <;> simp only [bind, Except.bind] at h
  · simp [refuse] at h
  rcases he : c.returnEnvelope with _ | env <;> rw [he] at h <;> simp only at h
  · simp [refuse] at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  rcases hp : c.disposition with _ | ⟨df, ds, fr⟩ <;> rw [hp] at h <;> simp only at h
  · simp [refuse] at h
  obtain ⟨h2, h⟩ := req_bind_ok h
  obtain ⟨h3, h⟩ := req_bind_ok h
  rcases hf : c.feedback with _ | fb <;> rw [hf] at h <;> simp only at h
  · simp [refuse] at h
  obtain ⟨h4, h⟩ := req_bind_ok h
  obtain ⟨h5, h⟩ := req_bind_ok h
  have h6 := req_ok h
  simp only [beq_iff_eq, Bool.and_eq_true] at h1 h2 h4 h5 h6
  subst h3
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨d, j, env, fb, rfl, h6, rfl, h1, rfl, rfl, h4, h5⟩

/-! ## §55.6 Freeze and intervention -/

/-- `[GM-GML-135]`. -/
@[gaimua_req "GM-GML-135"]
def freeze (records : List (String × String)) : J Unit := do
  req (["request", "authorisation", "execution"].all fun k => (records.lookup k).any (!·.isEmpty)) "F-CYC-DETECTOR-FREEZES"
    "records" "a freeze has separate request, authorisation and execution records"
  let actors := ["request", "authorisation", "execution"].filterMap fun k => records.lookup k
  req (actors.eraseDups.length == 3 && !(records.lookup "detector").any actors.contains) "F-CYC-DETECTOR-FREEZES" "actors"
    "detection emits evidence; the detector does not request, authorise or execute the freeze"

def effectKinds : List String := ["freeze", "unfreeze", "approve_target", "reject_target", "waive", "quarantine"]

/-- `[GM-GML-136]`. -/
@[gaimua_req "GM-GML-136"]
def intervene (fields : List String) (effectKind : String) (prohibited : List String) (viaCarrier : Bool) : J Unit := do
  req (["trigger", "subject", "branch", "authority_identity", "capability"].all fields.contains) "F-CYC-EFFECT-OUTSIDE-CARRIER"
    "fields" "an intervention names its trigger, sealed subject, branch, authority and capability"
  req (effectKinds.contains effectKind && !prohibited.isEmpty) "F-CYC-EFFECT-OUTSIDE-CARRIER" "effect"
    "the effect kind is a declared one and the prohibited consequences are recorded"
  req viaCarrier "F-CYC-EFFECT-OUTSIDE-CARRIER" "carrier" "every effect reaches the system through the single effect carrier"

/-- Target identity: the bytes of the statement, binders, quantifiers and assumptions. -/
def targetId (statement : String) (binders quantifiers assumptions : List String) : String :=
  Hex.encode (Sha256.hash (String.intercalate "\n" ([statement] ++ ["--binders"] ++ binders ++ ["--quantifiers"] ++
    quantifiers ++ ["--assumptions"] ++ assumptions)).toUTF8)

/-- `[GM-GML-137]`. -/
@[gaimua_req "GM-GML-137"]
def applyApproval (reviewed applied : String) : J Unit :=
  req (reviewed == applied) "F-CYC-TARGET-ALTERED" "target"
    "an approval covers the target bytes reviewed; an altered target is a different target"

def waivable : List String := ["retention_window", "rate_limit", "report_format", "scheduling", "resource_profile"]

/-- `[GM-GML-138]`. -/
@[gaimua_req "GM-GML-138"]
def waive (rule : String) (fields : List String) : J Unit := do
  req (waivable.contains rule) "F-CYC-WAIVER-MATHEMATICAL" "rule"
    s!"{rule} is not in the closed waivable set; a waiver alters no mathematical obligation or authority assignment"
  req (["rationale", "compensating_controls", "affected_artifacts", "duration", "authority", "worst_case"].all fields.contains)
    "F-CYC-WAIVER-MATHEMATICAL" "fields"
    "a waiver names its rationale, compensating controls, affected artifacts, duration, authority and worst case"

/-! ## §55.7 The campaign -/

structure Campaign where
  question : String
  stagesRefs : List String
  openDescendants : List String
  forwardClosure : Bool
  replayAddress : String
  /-- The premises of the exit argument, as edges of a dependency graph. -/
  premises : List (String × String)
  exit : String
  deriving DecidableEq, Repr

/-- What the exit argument rests on, transitively (bounded by the number of edges). -/
def reach (es : List (String × String)) : Nat → List String → List String
  | 0, seen => seen
  | n + 1, seen =>
    let next := (es.filter fun (a, _) => seen.contains a).map (·.2)
    let seen' := seen ++ next.filter (!seen.contains ·)
    if seen'.length == seen.length then seen else reach es n seen'

def closureDeclaration : String := "declaration_of_closure"

/-- `[GM-GML-139]`, `[GM-GML-140]`. -/
@[gaimua_req "GM-GML-139" "GM-GML-140"]
def checkExit (c : Campaign) : J Unit := do
  req (!c.replayAddress.isEmpty && !c.question.isEmpty && !c.stagesRefs.isEmpty) "F-CYC-CIRCULAR-EXIT" "record"
    "a campaign is a replay-addressable causal record linking its question and stages to its exit"
  req c.openDescendants.isEmpty "F-CYC-EXIT-WITH-OPEN" "open_descendants"
    s!"a campaign with open required descendants {c.openDescendants} is open"
  req c.forwardClosure "F-CYC-EXIT-WITH-OPEN" "forward_closure" "every required consequence reaches a typed terminal"
  req (!(reach c.premises (c.premises.length + 1) [c.exit]).contains closureDeclaration) "F-CYC-CIRCULAR-EXIT" "argument"
    "the closure argument does not rest on the declaration of closure"

@[gaimua_req "GM-GML-140"]
theorem checkExit_sound {c : Campaign} (h : checkExit c = .ok ()) :
    c.openDescendants = [] ∧ c.forwardClosure = true ∧
      closureDeclaration ∉ reach c.premises (c.premises.length + 1) [c.exit] := by
  unfold checkExit at h
  obtain ⟨_, h⟩ := req_bind_ok h
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨h2, h⟩ := req_bind_ok h
  have h3 := req_ok h
  refine ⟨List.isEmpty_iff.mp h1, h2, ?_⟩
  simpa using h3

/-! ## §55.10 Worked example: one turn of the cycle -/

namespace Example

def rank : List (String × Nat) :=
  [("world_producer", 0), ("language_producer", 0), ("producer", 0), ("coordination_detector", 0),
   ("boundary_validator", 1), ("semantic_validator", 1), ("proof_receipt_issuer", 1), ("freeze_requester", 1),
   ("use_activation", 2), ("status_authority", 2), ("freeze_authoriser", 2), ("publication_authority", 3),
   ("freeze_executor", 3)]

example : (checkChains rank |>.isOk) = true := by decide +kernel

def fwd : Envelope := ⟨"t1", .worldToLanguage, .world "W0", .language "L0", true, "closure:1", "k1", "manifest:1"⟩
def ret : Envelope := ⟨"t2", .languageToWorld, .language "L1", .world "W0", true, "closure:2", "k2", "manifest:1"⟩

def judgment : Judgment :=
  ⟨.expressivity, ["attempt:1", "null:2"], ["validator_outage"], ["sampling"], "question", "reviewer:R", "proposer:P"⟩

def chain : Chain := ⟨some ("deficit:1", judgment), some ret, some ("t2", "eligible", true), some "deficit:1", "T", "T"⟩

example : (returnDisposition fwd ret "t2" |>.isOk) = true := by decide +kernel
example : (returnDisposition fwd ret "t1").toOption.isNone = true := by decide +kernel
example : (requestProbe chain |>.isOk) = true := by decide +kernel
/-- Reading expressivity pressure as authorising the probe directly is refused. -/
example : (requestProbe { chain with returnEnvelope := none }).toOption.isNone = true := by decide +kernel

end Example

end GaiMua.Language.Cycle
