module

public import GaiMua.Req

/-!
# The authority structure of Part I: rings, roles, planes, roots, closures, independence, the evidence flow

Each table of Chapters 1, 3, 6 and 7 is a total function here, and the theorems state the properties the clauses
require of the table: a role's prohibitions are refusals; there are exactly seven roots, pairwise distinct, each
owning exactly one judgment; the fifteen self-authorising acts of `[GM-KER-016]` are refused; independence needs
all six dimensions and a third-party attestation; the typed evidence flow crosses a principal boundary at every
arrow and cannot omit the independent evaluation or the unsigned request. Refusals carry the failure identifiers of
the chapters, so the orchestrator reports them verbatim.
-/

@[expose] public section

namespace GaiMua.Structure

/-! ## The three rings (§1.3) and the five roles (§1.5) -/

inductive Ring where
  | trusted | certified | proposing
  deriving DecidableEq, Repr

/-- The acts of §1.5, as named there. -/
inductive Act where
  | draft | retrieve | propose | elaborate | requestComputation
  | seal | certify | sign | promote | publish | retract | rollBack
  | checkProperty | emitScopedResult | emitFailure | changeTarget | changeStatus | selfAuthorise
  | validateRecords | issueJudgment | assembleDossier | rewriteOutput | inferJudgment
  | authoriseStatusEvent | rejectStatusEvent | authorisePublication | authoriseRetraction | eraseHistory | settleUnknown
  | readApprovedTelemetry | evaluate | reward | train | mutate | canary
  deriving DecidableEq, Repr

inductive Role where
  | proposal | scopedComputation | evidenceGovernance | externalAuthority | evolutionContract
  deriving DecidableEq, Repr

/-- What each role may do; everything else is refused. -/
def Role.may : Role → Act → Bool
  | .proposal, a => a ∈ [Act.draft, .retrieve, .propose, .elaborate, .requestComputation]
  | .scopedComputation, a => a ∈ [Act.checkProperty, .emitScopedResult, .emitFailure]
  | .evidenceGovernance, a => a ∈ [Act.validateRecords, .issueJudgment, .assembleDossier]
  | .externalAuthority, a => a ∈ [Act.authoriseStatusEvent, .rejectStatusEvent, .authorisePublication,
      .authoriseRetraction]
  | .evolutionContract, a => a ∈ [Act.readApprovedTelemetry]

/-- The ring of a role: proposal in the proposing ring, scoped computation in the certified ring, the rest trusted. -/
def Role.ring : Role → Ring
  | .proposal => .proposing
  | .scopedComputation => .certified
  | .evolutionContract => .proposing
  | _ => .trusted

/-- The proposing ring signs nothing, writes no status, promotes nothing (`[GM-KER-005]`). -/
@[gaimua_req "GM-KER-005" "GM-CAP-002"]
theorem proposal_prohibitions :
    ∀ a ∈ [Act.seal, .certify, .sign, .promote, .publish, .retract, .rollBack, .changeStatus],
      Role.proposal.may a = false := by decide

/-- Evidence governance does not rewrite a producer's output or infer a judgment not issued (`[GM-CAP-003]`). -/
@[gaimua_req "GM-CAP-003"]
theorem governance_prohibitions :
    Role.evidenceGovernance.may .rewriteOutput = false ∧ Role.evidenceGovernance.may .inferJudgment = false := by decide

/-- The external authority does not erase history or settle an unknown (`[GM-CAP-004]`). -/
@[gaimua_req "GM-CAP-004"]
theorem external_prohibitions :
    Role.externalAuthority.may .eraseHistory = false ∧ Role.externalAuthority.may .settleUnknown = false := by decide

/-- The evolution contract only reads approved telemetry (`[GM-CAP-005]`, `[GM-KER-027]`, `[GM-KER-039]`). -/
@[gaimua_req "GM-CAP-005" "GM-KER-027" "GM-KER-039"]
theorem evolution_contract_read_only :
    ∀ a, Role.evolutionContract.may a = true → a = .readApprovedTelemetry := by
  intro a h; cases a <;> simp_all [Role.may]

/-- No role other than the external authority authorises a status event, and none of the five both proposes and
authorises (`[GM-KER-022]`: a component does not authorise its own output). -/
@[gaimua_req "GM-KER-022" "GM-KER-025"]
theorem no_role_proposes_and_authorises :
    ∀ r : Role, ¬ (r.may .propose = true ∧ r.may .authoriseStatusEvent = true) := by
  intro r; cases r <;> decide

/-- A principal registration names exactly one role (`[GM-CAP-002]`). -/
def registerRoles (roles : List Role) : Except (String × String) Role :=
  match roles with
  | [r] => .ok r
  | [] => .error ("F-KER-ROLE-ABSENT", "a principal holds exactly one role; none was given")
  | _ => .error ("F-KER-ROLES-MERGED", "a principal holds exactly one role; several were given")

def Role.name : Role → String
  | .proposal => "proposal"
  | .scopedComputation => "scoped_computation"
  | .evidenceGovernance => "evidence_governance"
  | .externalAuthority => "external_authority"
  | .evolutionContract => "evolution_contract"

/-- An act by a principal of a given role: permitted, or refused with the ring violation of `[GM-KER-004]`. -/
def act (r : Role) (a : Act) : Except (String × String) Unit :=
  if r.may a then .ok ()
  else if r.ring == .proposing && (a == .sign) then
    .error ("F-KER-SIGN-CAP-ABSENT", s!"{r.name} holds no signing capability")
  else .error ("F-KER-RING-VIOLATION", s!"{r.name} may not perform the act")

/-- An act is permitted exactly when the role's table permits it; every other act is refused. -/
@[gaimua_req "GM-KER-004" "GM-CAP-002"]
theorem act_ok_iff (r : Role) (a : Act) : act r a = .ok () ↔ r.may a = true := by
  unfold act
  by_cases h : r.may a = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro e; split at e <;> cases e
    · intro e; cases e

/-! ## The five planes (Chapter 3) -/

inductive Plane where
  | A | B | C | D | E
  deriving DecidableEq, Repr

/-- The three forbidden crossings of `[GM-KER-010]`. -/
inductive Crossing where
  | bToD | cToDWithoutA | eBroadening
  deriving DecidableEq, Repr

def Crossing.wire : Crossing → String
  | .bToD => "B_to_D"
  | .cToDWithoutA => "C_to_D_without_A"
  | .eBroadening => "E_broadening"

/-- A movement of an artifact into Plane D, or an act of Plane E: the crossing it would make, if forbidden.
`certified` is the presence of Plane C evidence, `fidelity` of a Plane A judgment, `broadens` whether a Plane E
act would widen an authorisation, a scope or a status. -/
def crossing (src dst : Plane) (certified fidelity broadens : Bool) : Option Crossing :=
  if src == .E && broadens then some .eBroadening
  else if dst == .D && !certified then some .bToD
  else if dst == .D && !fidelity then some .cToDWithoutA
  else none

/-- Plane D receives nothing without Plane C evidence and a Plane A judgment, and Plane E broadens nothing
(`[GM-KER-008]`, `[GM-KER-010]`, `[GM-RUN-001]`, `[GM-PRM-003]`). -/
@[gaimua_req "GM-KER-008" "GM-KER-010" "GM-RUN-001" "GM-PRM-003"]
theorem crossing_none (src dst : Plane) (c f b : Bool) (h : crossing src dst c f b = none) :
    (dst = .D → c = true ∧ f = true) ∧ (src = .E → b = false) := by
  unfold crossing at h
  refine ⟨fun hd => ?_, fun he => ?_⟩
  · subst hd
    by_cases hb : (src == .E && b) = true
    · simp [hb] at h
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and] at h
      cases c <;> cases f <;> simp_all
  · subst he
    cases b <;> simp_all

/-- Signals without semantic authority (`[GM-KER-040]`, `[GM-KER-019]`): none of them grounds a status change or an
authoritative act. -/
inductive Signal where
  | observability | consensus | confidence | novelty | utility | vote | score | debate
  deriving DecidableEq, Repr

def groundsAuthority : Signal → Bool := fun _ => false

def signalRefusal : Signal → String
  | .vote | .score | .debate => "F-SLF-AGGREGATE-AUTHORITY"
  | _ => "F-PLN-SIGNAL-AS-AUTHORITY"

/-- No observability, consensus, confidence, novelty, utility, vote, score or debate signal grounds authority. -/
@[gaimua_req "GM-KER-040" "GM-KER-019"]
theorem signals_carry_no_authority : ∀ s : Signal, groundsAuthority s = false := fun _ => rfl

/-! ## The seven roots (§6.2; [S01, Vol. VI, §2.2, p. 13087]) -/

/-- The judgment a root owns. -/
inductive Judgment where
  | replayProof | sealTarget | fixProvenance | constrainActions | authenticate | applyTransition | restoreBundle
  deriving DecidableEq, Repr

structure Root where
  ordinal : Nat
  stableId : String
  canonicalRole : String
  judgment : Judgment
  deriving DecidableEq, Repr

/-- The seven slots, with the stable identifiers and canonical roles of the source. -/
def roots : List Root := [
  ⟨1, "V5-ROOT-PROOF-KERNEL-AXIOMS", "proof-kernel root", .replayProof⟩,
  ⟨2, "V5-ROOT-TARGET-FIDELITY", "target-fidelity root", .sealTarget⟩,
  ⟨3, "V5-ROOT-PROVENANCE", "provenance root", .fixProvenance⟩,
  ⟨4, "V5-ROOT-SAFETY-POLICY", "capability-and-policy root", .constrainActions⟩,
  ⟨5, "V5-ROOT-SIGNING", "signing root", .authenticate⟩,
  ⟨6, "V5-ROOT-PROMOTION-AUTHORITY", "promotion authority", .applyTransition⟩,
  ⟨7, "V5-ROOT-ROLLBACK-CONTROLLER", "rollback controller", .restoreBundle⟩]

/-- Exactly seven roots, with distinct ordinals, identifiers, roles and judgments (`[GM-KER-012]`). -/
@[gaimua_req "GM-KER-012"]
theorem seven_roots :
    roots.length = 7 ∧ (roots.map (·.ordinal)).Nodup ∧ (roots.map (·.stableId)).Nodup ∧
      (roots.map (·.canonicalRole)).Nodup ∧ (roots.map (·.judgment)).Nodup := by decide

/-- A root exercises a judgment exactly when it owns it (`[GM-KER-013]`). -/
def rootMay (r : Root) (j : Judgment) : Bool := r.judgment == j

/-- No two of the seven roots exercise the same judgment. -/
@[gaimua_req "GM-KER-013"]
theorem root_narrow (r r' : Root) (hr : r ∈ roots) (hr' : r' ∈ roots) (j : Judgment)
    (h : rootMay r j = true) (h' : rootMay r' j = true) : r = r' := by
  have key : ∀ x ∈ roots, ∀ y ∈ roots, x.judgment = y.judgment → x = y := by decide
  simp only [rootMay, beq_iff_eq] at h h'
  exact key r hr r' hr' (h.trans h'.symm)

/-- Registering a principal for more than one root, or an eighth root, is refused (`[GM-KER-012]`). -/
def registerRoot (existing : List (String × Nat)) (principal : String) (ordinal : Nat) : Except (String × String) Unit :=
  if !(roots.any (·.ordinal == ordinal)) then .error ("F-ROT-ROOT-UNKNOWN", s!"there is no root {ordinal}; exactly seven exist")
  else if existing.any (fun e => e.1 == principal && e.2 != ordinal) then
    .error ("F-ROT-ROOTS-MERGED", s!"{principal} already holds another root")
  else .ok ()

/-! ## The five prohibited closures (§7.5) and material roles (`[GM-KER-016]`, `[GM-KER-020]`) -/

inductive Material where
  | produced | selected | activated | failed
  deriving DecidableEq, Repr

inductive AuthAct where
  | prove | certify | sign | promote | rollBack | attestActivation | absolve
  deriving DecidableEq, Repr

inductive Closure where
  | produceProve | produceCertify | selectPromote | activateAttest | failAbsolve
  deriving DecidableEq, Repr

/-- The authoritative acts a principal holding a material role on the artifact may not perform, with the closure
and the failure identifier of §7.13. -/
def selfAct (m : Material) (a : AuthAct) : Option (Option Closure × String) :=
  match m, a with
  | .produced, .prove => some (some .produceProve, "F-SLF-PRODUCER-AS-AUTHORITY")
  | .produced, .certify => some (some .produceCertify, "F-SLF-PRODUCER-AS-AUTHORITY")
  | .produced, .sign | .produced, .promote | .produced, .rollBack => some (none, "F-SLF-PRODUCER-AS-AUTHORITY")
  | .selected, .promote => some (some .selectPromote, "F-SLF-SELECTOR-AS-AUTHORITY")
  | .selected, .prove | .selected, .certify | .selected, .sign | .selected, .rollBack =>
      some (none, "F-SLF-SELECTOR-AS-AUTHORITY")
  | .activated, .attestActivation => some (some .activateAttest, "F-SLF-ACTIVATOR-AS-ATTESTOR")
  | .activated, .prove | .activated, .certify | .activated, .sign | .activated, .promote | .activated, .rollBack =>
      some (none, "F-SLF-ACTIVATOR-AS-ATTESTOR")
  | .failed, .absolve | .failed, .rollBack => some (some .failAbsolve, "F-SLF-FAILURE-SELF-ABSOLVED")
  | _, _ => none

/-- The fifteen acts of `[GM-KER-016]` (producer, selector, activator × prove, certify, sign, promote, roll back)
are all refused. -/
@[gaimua_req "GM-KER-016" "GM-KER-022" "GM-PRM-026"]
theorem fifteen_refused :
    ∀ m ∈ [Material.produced, .selected, .activated], ∀ a ∈ [AuthAct.prove, .certify, .sign, .promote, .rollBack],
      (selfAct m a).isSome = true := by decide

/-- Each of the five closures is refused with the closure named (`[GM-KER-020]`). -/
@[gaimua_req "GM-KER-020"]
theorem five_closures_refused :
    selfAct .produced .prove = some (some .produceProve, "F-SLF-PRODUCER-AS-AUTHORITY") ∧
    selfAct .produced .certify = some (some .produceCertify, "F-SLF-PRODUCER-AS-AUTHORITY") ∧
    selfAct .selected .promote = some (some .selectPromote, "F-SLF-SELECTOR-AS-AUTHORITY") ∧
    selfAct .activated .attestActivation = some (some .activateAttest, "F-SLF-ACTIVATOR-AS-ATTESTOR") ∧
    selfAct .failed .absolve = some (some .failAbsolve, "F-SLF-FAILURE-SELF-ABSOLVED") := by decide

/-! ## Independence (§7.2, `[GM-KER-017]`, `[GM-KER-018]`, `[GM-KER-047]`) -/

/-- A separation value: `Separated`, `Shared`, or (for evaluation data only) `NotApplicable`. -/
def separatedOk (dim value : String) : Bool :=
  value == "Separated" || (dim == "evaluation_data" && value == "NotApplicable")

def independenceDims : List String :=
  ["executable_version", "mutable_state", "evaluation_data", "credentials", "execution_domain",
   "institutional_responsibility"]

/-- The independence judgment: the first failing dimension, or success. -/
def independence (producer checker attestedBy : String) (dims : List (String × String)) :
    Except (String × String) Unit :=
  if producer == checker then .error ("F-SLF-INDEPENDENCE-BY-PROCESS", "principal")
  else if attestedBy == producer || attestedBy == checker || attestedBy.isEmpty then
    .error ("F-SLF-INDEPENDENCE-SELF-ATTESTED", "attested_by")
  else match independenceDims.find? (fun d => match dims.lookup d with
      | some v => !separatedOk d v
      | none => true) with
    | some d => .error ("F-SLF-INDEPENDENCE-BY-PROCESS", d)
    | none => .ok ()

/-- Independence holds only when every dimension is separated and a third party attested it; process identity alone
(a different checker name, nothing else) never suffices. -/
@[gaimua_req "GM-KER-017" "GM-KER-018" "GM-KER-047" "GM-PRM-006"]
theorem independence_ok (p c a : String) (dims : List (String × String)) (h : independence p c a dims = .ok ()) :
    p ≠ c ∧ a ≠ p ∧ a ≠ c ∧ ∀ d ∈ independenceDims, ∃ v, dims.lookup d = some v ∧ separatedOk d v = true := by
  unfold independence at h
  by_cases h1 : (p == c) = true
  · simp [h1] at h
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (a == p || a == c || a.isEmpty) = true
    · simp [h2] at h
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h1 h2
      refine ⟨h1, h2.1.1, h2.1.2, fun d hd => ?_⟩
      split at h
      · cases h
      · rename_i hnone
        have := List.find?_eq_none.mp hnone d hd
        cases hl : dims.lookup d with
        | none => simp [hl] at this
        | some v => exact ⟨v, rfl, by simpa [hl] using this⟩

/-- Process identity alone: no dimension recorded. It is refused. -/
@[gaimua_req "GM-KER-017"]
theorem process_identity_insufficient : (independence "producer" "checker" "auditor" []).isOk = false := by decide

/-! ## The typed evidence flow (§7.4, `[GM-PRM-011]`) -/

/-- The kinds of the flow in their order: candidate, independent evaluation request, evaluation report, unsigned
promotion request, signed decision. -/
def flowKinds : List String :=
  ["CandidateRecord", "IndependentEvaluationRequest", "EvaluationReport", "UnsignedPromotionRequest", "SignedDecision"]

def consecutiveDistinct : List String → Bool
  | a :: b :: rest => a != b && consecutiveDistinct (b :: rest)
  | _ => true

/-- A flow of (kind, actor) steps: the kinds must be exactly the flow, and consecutive actors distinct. -/
def checkFlow (steps : List (String × String)) : Except (String × String) Unit :=
  let kinds := steps.map (·.1)
  if kinds != flowKinds then
    match flowKinds.find? (fun k => !kinds.contains k) with
    | some k => .error ("F-SLF-FLOW-SHORTCUT", s!"the flow omits {k}")
    | none => .error ("F-SLF-FLOW-SHORTCUT", "the flow is not in the order of §7.4")
  else if !consecutiveDistinct (steps.map (·.2)) then
    .error ("F-SLF-CONSECUTIVE-ACTOR", "one principal holds two consecutive steps")
  else .ok ()

/-- An accepted evidence flow has exactly the five kinds of §7.4 in order, and no principal holds two consecutive steps. -/
@[gaimua_req "GM-PRM-011"]
theorem flow_ok (steps : List (String × String)) (h : checkFlow steps = .ok ()) :
    steps.map (·.1) = flowKinds ∧ consecutiveDistinct (steps.map (·.2)) = true := by
  unfold checkFlow at h
  simp only at h
  by_cases h1 : (steps.map (·.1) != flowKinds) = true
  · simp only [h1, ↓reduceIte] at h; split at h <;> cases h
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h1
    by_cases h2 : (!consecutiveDistinct (steps.map (·.2))) = true
    · simp [h2] at h
    · simp only [Bool.not_eq_true', Bool.not_eq_false] at h2
      exact ⟨h1, by simpa using h2⟩

end GaiMua.Structure
