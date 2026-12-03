module

public import GaiMua.Core.Universe.Boundary

/-!
# Chapter 73: the discovery cycle — openings, the two state machines, carry-forward, succession, closure

Every judgment returns its record or a typed failure of §73.8; each is stated by a soundness theorem, and the
discovery engine (`GaiMua.Discover.Loop`, `gaimua.discover`) records its runs against these judgments.

* **Opening** (`[GM-RMD-003]`): a turn opens from a recorded obstruction or language deficit, never from a signal
  (`openTurn`, `F-DCY-SIGNAL-OPENED`).
* **The six negative facts** (`[GM-RMD-004]`): each is refused at the transition it governs, with that transition's
  code (`negativeFact`): an obstruction does not prove that enlargement is necessary (`F-GCA-ENLARGEMENT-INFERRED`),
  a richer vocabulary does not establish its denotations (`F-GRM-SATISFACTION-UNCONDITIONED`), a well-formed
  candidate world is not established (`F-MEC-ENGINE-COLLAPSE`), a bounded result is not an unrestricted theorem
  (`F-GCA-BOUNDED-AS-TOTAL`), transport does not imply equivalence (`F-ENG-TRANSPORT-AS-EQUIVALENCE`), eligibility does
  not perform promotion (`F-PRO-ELIGIBILITY-AS-AUTHORIZATION`).
* **Abstraction** (`[GM-RMD-005]`): the originating obstruction is carried as resolved with evidence or unrecovered
  with its losses (`closeTurn`, `F-DCY-QUESTION-CHANGED`).
* **The machines** (`[GM-RMD-006]`, `[GM-RMD-007]`): `SM-GMUS-RISING-SEA` and `SM-GMLS-RISING-SEA` as edge tables
  (`uEdges`, `lEdges`); a path is admitted only along drawn edges (`uPath`, `lPath`): a disposition entered from a
  state other than `COHERENCE_CHECKED` is early (`F-DCY-DISPOSITION-EARLY`), leaving `PARTIAL` or `FAILED` is an
  advance of a non-computed plan (`F-DCY-NONCOMPUTED-ADVANCED`), any other undrawn edge has no rule
  (`F-GAT-TRANSITION-UNNAMED`). A disposition is operational: reporting it as an epistemic status is refused
  (`reportDisposition`, `F-DCY-DISPOSITION-AS-STATUS`).
* **Separation of principals** (`[GM-RMD-008]`, `[GM-RMD-105]`): the proposer of a cover executes, certifies,
  promotes or publishes nothing of it (`principals`); every role acts only within its row of §73.5 (`roleAct`).
* **Budget** (`[GM-RMD-009]`): fixed per plan version; a change of budget is a new plan version (`rebudget`,
  `F-DCY-BUDGET-GROWN`); exhaustion is reported as exhaustion (`reportExhaustion`, `F-DCY-EXHAUSTION-INTERPRETED`).
* **Carry-forward** (`[GM-RMD-010]`, `[GM-RMD-011]`): a non-computed turn emits a residual or a non-equivalence
  (`carryForward`, `F-DCY-FAILURE-DISCARDED`); a witnessed non-equivalence carries a scoped witness against its
  criterion (`nonEquivalence`, `F-DCY-ABSENCE-AS-WITNESS`), and no non-existence of an inverse is derived from its
  unavailability (`F-DCY-INVERSE-DENIED`).
* **Succession** (`[GM-RMD-012]`, `[GM-RMD-015]`, `[GM-RMD-016]`): a successor reads its predecessor by reference
  and does not change it (`F-DCY-PREDECESSOR-MUTATED`) nor repeat its methods without a declared structural
  difference (`F-DCY-RELABELLED-REPEAT`); a child is admitted by an independent route with nine fresh identity
  fields and inherits nothing (`admitChild`, `F-DCY-INHERITED-AUTHORITY`); a running generation does not rewrite
  itself (`generationAct`, `F-DCY-SELF-REWRITE`).
* **Closure and gain** (`[GM-RMD-013]`, `[GM-RMD-014]`, `[GM-RMD-017]`): a campaign closes on accounting
  (`closeCampaign`, `F-DCY-CLOSURE-INCOMPLETE`), closure is not a result, and no conclusion is drawn from
  completion, depth, consensus, novelty, cost, popularity or a score (`conclude`, `F-DCY-CLOSURE-AS-RESULT`); a gain
  judgment names its benchmark, scope and evidence (`gainJudgment`, `F-DCY-GAIN-UNBENCHMARKED`).
-/

@[expose] public section

namespace GaiMua.Cycle

open Check Identity Universe

/-! ## Opening and the six negative facts -/

inductive Opening where
  | obstruction (ref : String)
  | deficit (ref : String)
  | signal (kind : String)
  deriving DecidableEq, Repr

/-- `[GM-RMD-003]`: a turn opens from a recorded obstruction or language deficit. -/
@[gaimua_req "GM-RMD-003"]
def openTurn : Opening → J Unit
  | .obstruction r => req (!r.isEmpty) "F-DCY-SIGNAL-OPENED" "input_ref" "the obstruction profile is not recorded"
  | .deficit r => req (!r.isEmpty) "F-DCY-SIGNAL-OPENED" "input_ref" "the language deficit is not recorded"
  | .signal k => refuse "F-DCY-SIGNAL-OPENED" "input_ref" s!"a turn does not open from a signal ({k})"

/-- An accepted opening is a recorded obstruction or language deficit. -/
@[gaimua_req "GM-RMD-003"]
theorem openTurn_sound (o : Opening) (h : openTurn o = .ok ()) :
    ∃ r, r ≠ "" ∧ (o = .obstruction r ∨ o = .deficit r) := by
  cases o with
  | obstruction r =>
    have := req_ok h; exact ⟨r, by simpa using this, .inl rfl⟩
  | deficit r =>
    have := req_ok h; exact ⟨r, by simpa using this, .inr rfl⟩
  | signal k => simp [openTurn, refuse] at h

inductive NegativeFact where
  | enlargementNecessary | denotationsExist | worldEstablished | boundedUnrestricted | transportEquivalence
  | eligibilityPromotes
  deriving DecidableEq, Repr

def NegativeFact.code : NegativeFact → String
  | .enlargementNecessary => "F-GCA-ENLARGEMENT-INFERRED"
  | .denotationsExist => "F-GRM-SATISFACTION-UNCONDITIONED"
  | .worldEstablished => "F-MEC-ENGINE-COLLAPSE"
  | .boundedUnrestricted => "F-GCA-BOUNDED-AS-TOTAL"
  | .transportEquivalence => "F-ENG-TRANSPORT-AS-EQUIVALENCE"
  | .eligibilityPromotes => "F-PRO-ELIGIBILITY-AS-AUTHORIZATION"

/-- `[GM-RMD-004]`: asserting a negative fact as a consequence is refused at its transition. -/
@[gaimua_req "GM-RMD-004"]
def negativeFact (f : NegativeFact) : J Unit := refuse f.code "consequence" "one of the six negative facts of §73.1"

/-- Every negative fact is refused, with the code of the transition it governs. -/
@[gaimua_req "GM-RMD-004"]
theorem negativeFact_refused (f : NegativeFact) : ∃ r : Refusal, negativeFact f = .error r ∧ r.code = f.code :=
  ⟨_, rfl, rfl⟩

/-! ## The abstraction step -/

inductive Original where
  | resolved (evidence : List String)
  | unrecovered (losses : List String)
  | unstatable
  deriving DecidableEq, Repr

/-- `[GM-RMD-005]`. -/
@[gaimua_req "GM-RMD-005"]
def closeTurn : Original → J Unit
  | .resolved ev => req (!ev.isEmpty) "F-DCY-QUESTION-CHANGED" "original_obstruction_status" "resolved without evidence"
  | .unrecovered ls => req (!ls.isEmpty) "F-DCY-QUESTION-CHANGED" "original_obstruction_status" "no losses recorded"
  | .unstatable => refuse "F-DCY-QUESTION-CHANGED" "original_obstruction_status"
      "the originating obstruction became unstatable with no record"

/-- A closed turn carries the original obstruction as resolved with evidence or unrecovered with losses. -/
@[gaimua_req "GM-RMD-005"]
theorem closeTurn_sound (o : Original) (h : closeTurn o = .ok ()) :
    (∃ ev, ev ≠ [] ∧ o = .resolved ev) ∨ (∃ ls, ls ≠ [] ∧ o = .unrecovered ls) := by
  cases o with
  | resolved ev => exact .inl ⟨ev, by simpa using req_ok h, rfl⟩
  | unrecovered ls => exact .inr ⟨ls, by simpa using req_ok h, rfl⟩
  | unstatable => simp [closeTurn, refuse] at h

/-! ## The two state machines -/

inductive U where
  | obstructionRegistered | extensionProposed | worldSpecified | probePlanned | received | routed | localized
  | realizationPlanned | executed | coherenceChecked | computed | partial_ | failed | recoveryAssessed
  | transportEvaluated | transported | dossierAssembled | eligibilityRequested
  deriving DecidableEq, Repr

def uEdges : List (U × U) :=
  [(.obstructionRegistered, .extensionProposed), (.extensionProposed, .worldSpecified), (.worldSpecified, .probePlanned),
   (.probePlanned, .received), (.received, .routed), (.routed, .localized), (.localized, .realizationPlanned),
   (.realizationPlanned, .executed), (.executed, .coherenceChecked), (.coherenceChecked, .computed),
   (.coherenceChecked, .partial_), (.coherenceChecked, .failed), (.computed, .recoveryAssessed),
   (.recoveryAssessed, .transportEvaluated), (.transportEvaluated, .transported),
   (.transportEvaluated, .dossierAssembled), (.transported, .dossierAssembled),
   (.dossierAssembled, .eligibilityRequested)]

def U.disposition : U → Bool
  | .computed | .partial_ | .failed => true
  | _ => false

/-- `[GM-RMD-006]`, `[GM-RMD-007]`: one transition of the universe branch. -/
@[gaimua_req "GM-RMD-006" "GM-RMD-007"]
def uStep (a b : U) : J Unit :=
  if uEdges.contains (a, b) then .ok ()
  else if a == .partial_ || a == .failed then
    refuse "F-DCY-NONCOMPUTED-ADVANCED" "disposition" "a PARTIAL or FAILED plan version has no transition"
  else if b.disposition then refuse "F-DCY-DISPOSITION-EARLY" "check_result" "the disposition precedes the coherence check"
  else refuse "F-GAT-TRANSITION-UNNAMED" "state" "the machine draws no such transition"

def uPath : List U → J Unit
  | a :: b :: rest => uStep a b >>= fun _ => uPath (b :: rest)
  | _ => .ok ()

/-- **Only along drawn edges.** -/
@[gaimua_req "GM-RMD-006" "GM-RMD-007"]
theorem uStep_sound (a b : U) (h : uStep a b = .ok ()) : (a, b) ∈ uEdges := by
  unfold uStep at h
  split at h
  · rename_i hc; simpa using hc
  · split at h <;> (try split at h) <;> simp [refuse] at h

/-- **A disposition only after the check, and only `COMPUTED` continues.** -/
@[gaimua_req "GM-RMD-006" "GM-RMD-007"]
theorem uStep_disposition (a b : U) (h : uStep a b = .ok ()) :
    (b.disposition = true → a = .coherenceChecked) ∧ (a = .partial_ ∨ a = .failed → False) := by
  have he := uStep_sound a b h
  constructor
  · intro hb; revert he; cases a <;> cases b <;> simp_all [uEdges, U.disposition]
  · rintro (rfl | rfl) <;> revert he <;> cases b <;> simp [uEdges]

inductive L where
  | deficitRecorded | contextAnalyzed | coverProposed | proposalAdmitted | proposalRejected | descentPlanned | new_
  | interpreted | covered | localRunning | localEmitted | verifying | mergeReady | gluing | bundleReady | mergeConflict
  | repairing | extensionProposed | grounded | boundedValidation | deficitRetested | released | refined | rejected
  deriving DecidableEq, Repr

def lEdges : List (L × L) :=
  [(.deficitRecorded, .contextAnalyzed), (.contextAnalyzed, .coverProposed), (.coverProposed, .proposalAdmitted),
   (.coverProposed, .proposalRejected), (.proposalAdmitted, .descentPlanned), (.descentPlanned, .new_),
   (.new_, .interpreted), (.interpreted, .covered), (.covered, .localRunning), (.localRunning, .localEmitted),
   (.localEmitted, .verifying), (.verifying, .mergeReady), (.mergeReady, .gluing), (.gluing, .bundleReady),
   (.verifying, .mergeConflict), (.mergeConflict, .repairing), (.repairing, .extensionProposed),
   (.extensionProposed, .grounded), (.grounded, .boundedValidation), (.boundedValidation, .deficitRetested),
   (.deficitRetested, .released), (.deficitRetested, .refined), (.deficitRetested, .rejected)]

/-- One transition of the language branch. -/
@[gaimua_req "GM-RMD-006"]
def lStep (a b : L) : J Unit :=
  req (lEdges.contains (a, b)) "F-GAT-TRANSITION-UNNAMED" "state" "the machine draws no such transition"

/-- **Only along drawn edges** (the language branch). -/
@[gaimua_req "GM-RMD-006"]
theorem lStep_sound (a b : L) (h : lStep a b = .ok ()) : (a, b) ∈ lEdges := by
  simpa using req_ok h

/-- The epistemic statuses a disposition is never reported as. -/
def epistemic : List String := ["proved", "established", "secure", "true", "false", "refuted", "publication-ready"]

/-- `[GM-RMD-006]`: a disposition is reported as an operational state only. -/
@[gaimua_req "GM-RMD-006"]
def reportDisposition (reported : String) : J Unit :=
  req (!epistemic.contains reported) "F-DCY-DISPOSITION-AS-STATUS" "disposition"
    "a disposition is an operational state, not an epistemic status"

/-! ## Principals and roles -/

/-- `[GM-RMD-008]`: the proposer of a cover is none of its executor, certifier, promoter or publisher. -/
@[gaimua_req "GM-RMD-008"]
def principals (proposer executor certifier promoter publisher : String) : J Unit :=
  req ([executor, certifier, promoter, publisher].all (· != proposer)) "F-DCY-PROPOSER-EXECUTED" "principal"
    "the principal that proposed the cover may not execute, certify, promote or publish it"

/-- The proposer of an accepted cover is none of its executor, certifier, promoter or publisher. -/
@[gaimua_req "GM-RMD-008"]
theorem principals_sound {p e c m u : String} (h : principals p e c m u = .ok ()) :
    e ≠ p ∧ c ≠ p ∧ m ≠ p ∧ u ≠ p := by
  have := req_ok h
  simp at this
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩

/-- The permitted actions of each role of §73.5. -/
def permitted : String → List String
  | "GCA" => ["propose-context", "propose-cover", "record-rationale", "request-execution"]
  | "GDRA" => ["execute-admitted-workflow", "check-local", "check-overlaps", "check-cocycles", "assemble-bundle",
      "emit-failure"]
  | "DDA" => ["execute-authorized-local", "append-local-result", "emit-failure"]
  | "AURORA" => ["check-formation", "check-typing", "emit-obligation"]
  | "GMUS" => ["propose-world", "execute-bounded-plan", "emit-residual", "request-eligibility"]
  | "evolution-contract" => ["read-approved-telemetry"]
  | _ => []

def statusActions : List String := ["certify", "promote", "publish", "retract", "deploy", "roll-back", "issue-proof-receipt"]

/-- `[GM-RMD-105]`: a role acts within its row. -/
@[gaimua_req "GM-RMD-105"]
def roleAct (role action : String) : J Unit :=
  if (permitted role).contains action then .ok ()
  else if role == "GCA" && action == "execute-own-cover" then
    refuse "F-DCY-PROPOSER-EXECUTED" "role" "GCA proposes; GDRA executes and assembles"
  else if statusActions.contains action then refuse "F-GAT-SELF-PROMOTION" "role" s!"{role} may not {action}"
  else refuse "F-GAT-WRITER-UNAUTHORISED" "role" s!"the row of {role} does not permit {action}"

/-- An accepted action is in the row of its role. -/
@[gaimua_req "GM-RMD-105"]
theorem roleAct_sound (r a : String) (h : roleAct r a = .ok ()) : a ∈ permitted r := by
  unfold roleAct at h
  split at h
  · rename_i hc; simpa using hc
  · split at h <;> (try split at h) <;> simp [refuse] at h

/-! ## Budget -/

structure Plan where
  version : String
  budget : Nat
  deriving DecidableEq, Repr

/-- `[GM-RMD-009]`: a different budget is a new plan version. -/
@[gaimua_req "GM-RMD-009"]
def rebudget (running new : Plan) : J Unit :=
  req (new.budget == running.budget || new.version != running.version) "F-DCY-BUDGET-GROWN" "budget"
    "a budget is enlarged only by a new plan version with its own identity"

/-- An accepted change of budget keeps the budget or changes the plan version. -/
@[gaimua_req "GM-RMD-009"]
theorem rebudget_sound (r n : Plan) (h : rebudget r n = .ok ()) : n.budget = r.budget ∨ n.version ≠ r.version := by
  have := req_ok h; simpa using this

/-- `[GM-RMD-009]`: exhaustion is reported as exhaustion. -/
@[gaimua_req "GM-RMD-009"]
def reportExhaustion (reported : String) : J Unit :=
  req (reported == "budget-exhausted") "F-DCY-EXHAUSTION-INTERPRETED" "disposition"
    "timeout reports budget exhaustion only"

/-! ## Carry-forward -/

/-- `[GM-RMD-010]`: a non-computed turn emits a residual or a non-equivalence. -/
@[gaimua_req "GM-RMD-010"]
def carryForward (computed : Bool) (residuals nonEquivalences : List String) : J Unit :=
  req (computed || !residuals.isEmpty || !nonEquivalences.isEmpty) "F-DCY-FAILURE-DISCARDED" "residual_refs"
    "a non-closing turn emits a residual or a non-equivalence record"

/-- An accepted non-computed turn has a residual or a non-equivalence. -/
@[gaimua_req "GM-RMD-010"]
theorem carryForward_sound {c : Bool} {rs ns : List String} (h : carryForward c rs ns = .ok ()) (hc : c = false) :
    rs ≠ [] ∨ ns ≠ [] := by
  have := req_ok h; subst hc; simp at this; rcases this with h | h <;> simp_all

inductive NonEq where
  | witnessed (witness criterion scope : String)
  | undetermined
  | inverseUnavailable
  deriving DecidableEq, Repr

/-- `[GM-RMD-011]`: a witnessed non-equivalence carries a scoped witness against its criterion; `inferred` is the
claim drawn from the record ("non-equivalent", "no-inverse"). -/
@[gaimua_req "GM-RMD-011"]
def nonEquivalence (n : NonEq) (inferred : String) : J Unit :=
  match n with
  | .witnessed w c s => req (!w.isEmpty && !c.isEmpty && !s.isEmpty) "F-DCY-ABSENCE-AS-WITNESS" "witness"
      "a witnessed non-equivalence requires a valid scoped witness against the declared criterion"
  | .undetermined => req (inferred != "non-equivalent") "F-DCY-ABSENCE-AS-WITNESS" "disposition"
      "EQUIVALENCE_UNDETERMINED states only that evidence is absent"
  | .inverseUnavailable => req (inferred != "no-inverse") "F-DCY-INVERSE-DENIED" "disposition"
      "INVERSE_UNAVAILABLE does not prove that no inverse exists"

/-! ## Succession -/

structure Generation where
  id : String
  digest : String
  route : String
  methods : List String
  identity : List String
  deriving DecidableEq, Repr

/-- `[GM-RMD-012]`: a successor reads its predecessor by reference, leaves it unchanged, and does not repeat it. -/
@[gaimua_req "GM-RMD-012"]
def propose (before after : Generation) (successorMethods : List String) (difference : String) : J Unit := do
  req (before.digest == after.digest) "F-DCY-PREDECESSOR-MUTATED" "predecessor" "a terminated plan's artifacts are immutable"
  req (!successorMethods.all before.methods.contains || !difference.isEmpty) "F-DCY-RELABELLED-REPEAT" "methods"
    "the successor repeats the attempted methods with no declared structural difference"

/-- An accepted successor left its predecessor unchanged, and a repetition declares its difference. -/
@[gaimua_req "GM-RMD-012"]
theorem propose_sound {b a : Generation} {ms : List String} {d : String} (h : propose b a ms d = .ok ()) :
    b.digest = a.digest ∧ (ms.all b.methods.contains = true → d ≠ "") := by
  obtain ⟨h1, h2⟩ := req_bind_ok h
  have h2 := req_ok h2
  refine ⟨by simpa using h1, fun hm => ?_⟩
  simp [hm] at h2
  simpa using h2

/-- `[GM-RMD-015]`: a child is admitted by an independent route, with nine fresh identity fields, inheriting
nothing. -/
@[gaimua_req "GM-RMD-015"]
def admitChild (parent child : Generation) (inherited : List String) : J Unit := do
  req (child.route != parent.route) "F-DCY-INHERITED-AUTHORITY" "admission_route_ref"
    "a child is admitted by a route independent of its parent"
  req (child.identity.length == 9 && child.identity.all (!parent.identity.contains ·)) "F-DCY-INHERITED-AUTHORITY"
    "child_identity" "all nine identity fields of the child are fresh"
  req inherited.isEmpty "F-DCY-INHERITED-AUTHORITY" "inherited"
    "a child inherits no proof, compatibility, effectivity, independence or authority"

/-- An admitted child has an independent route and inherits nothing. -/
@[gaimua_req "GM-RMD-015"]
theorem admitChild_sound {p c : Generation} {i : List String} (h : admitChild p c i = .ok ()) :
    c.route ≠ p.route ∧ i = [] := by
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  exact ⟨by simpa using h1, by simpa using req_ok h⟩

def selfRewrites : List String :=
  ["rewrite-objective", "select-evidence", "relax-checker", "grant-authority", "declare-true"]

/-- `[GM-RMD-016]`. -/
@[gaimua_req "GM-RMD-016"]
def generationAct (action : String) : J Unit :=
  req (!selfRewrites.contains action) "F-DCY-SELF-REWRITE" "action" "a running generation does not rewrite itself"

/-! ## Closure, conclusions and gain -/

/-- The seven representation fields of a closure, zeros included. -/
def representation : List String :=
  ["handoffs", "checker_results", "abstentions", "omissions", "losses", "taints", "open_obligations"]

/-- `[GM-RMD-013]`. -/
@[gaimua_req "GM-RMD-013"]
def closeCampaign (admitted : List String) (terminals : List (String × String)) (fields : List String)
    (reportedAsResult : Bool) : J Unit := do
  req (admitted.all fun g => terminals.any fun t => t.1 == g && !t.2.isEmpty) "F-DCY-CLOSURE-INCOMPLETE" "terminals"
    "every admitted generation and branch has a typed terminal"
  req (representation.all fields.contains) "F-DCY-CLOSURE-INCOMPLETE" "representation" "all seven fields are present"
  req (!reportedAsResult) "F-DCY-CLOSURE-AS-RESULT" "campaign_disposition" "closure is accounting, not theoremhood"

/-- An accepted closure gives every admitted generation a typed terminal and is not a result. -/
@[gaimua_req "GM-RMD-013"]
theorem closeCampaign_sound {a : List String} {t : List (String × String)} {f : List String} {r : Bool}
    (h : closeCampaign a t f r = .ok ()) : (∀ g ∈ a, ∃ x ∈ t, x.1 = g ∧ x.2 ≠ "") ∧ r = false := by
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  refine ⟨fun g hg => ?_, by simpa using req_ok h⟩
  have := List.all_eq_true.mp h1 g hg
  obtain ⟨x, hx, hx'⟩ := List.any_eq_true.mp this
  simp at hx'
  exact ⟨x, hx, hx'.1, hx'.2⟩

def notGrounds : List String := ["completion", "recursion-depth", "evaluator-consensus", "novelty", "cost", "popularity",
  "discovery-score"]

/-- `[GM-RMD-014]`: a conclusion is drawn only from a kernel receipt. -/
@[gaimua_req "GM-RMD-014"]
def conclude (ground : String) : J Unit := do
  req (!notGrounds.contains ground) "F-DCY-CLOSURE-AS-RESULT" "ground" s!"{ground} does not establish a theorem"
  req (ground == "kernel-receipt") "F-DCY-CLOSURE-AS-RESULT" "ground" "a conclusion rests on a kernel receipt"

/-- An accepted conclusion rests on a kernel receipt. -/
@[gaimua_req "GM-RMD-014"]
theorem conclude_sound (g : String) (h : conclude g = .ok ()) : g = "kernel-receipt" := by
  obtain ⟨-, h⟩ := req_bind_ok h
  simpa using req_ok h

/-- `[GM-RMD-017]`: a gain judgment names benchmark, scope and evidence, or is `NoMeasurableGain`. -/
@[gaimua_req "GM-RMD-017"]
def gainJudgment (noGain : Bool) (benchmark scope evidence : String) : J Unit :=
  req (noGain || (!benchmark.isEmpty && !scope.isEmpty && !evidence.isEmpty)) "F-DCY-GAIN-UNBENCHMARKED"
    "gain_judgment" "a gain judgment names its benchmark, scope and evidence"

/-! ## Controls (decided by the kernel), one per conformance test of §73.11 -/

def code {α : Type} : J α → String
  | .error r => r.code
  | .ok _ => ""

/-- T-DCY-001, T-DCY-003, T-DCY-004, T-DCY-005. -/
@[gaimua_req "GM-RMD-003" "GM-RMD-005" "GM-RMD-006" "GM-RMD-007"]
theorem controls_turn :
    code (openTurn (.signal "confidence")) = "F-DCY-SIGNAL-OPENED" ∧
    code (openTurn (.signal "missing-retrieval")) = "F-DCY-SIGNAL-OPENED" ∧
    code (openTurn (.obstruction "ob-1")) = "" ∧
    code (closeTurn .unstatable) = "F-DCY-QUESTION-CHANGED" ∧
    code (uStep .executed .computed) = "F-DCY-DISPOSITION-EARLY" ∧
    code (reportDisposition "proved") = "F-DCY-DISPOSITION-AS-STATUS" ∧
    code (uStep .partial_ .transportEvaluated) = "F-DCY-NONCOMPUTED-ADVANCED" ∧
    code (uStep .failed .transportEvaluated) = "F-DCY-NONCOMPUTED-ADVANCED" ∧
    code (uPath [.obstructionRegistered, .extensionProposed, .worldSpecified, .probePlanned, .received, .routed,
      .localized, .realizationPlanned, .executed, .coherenceChecked, .computed, .recoveryAssessed,
      .transportEvaluated, .dossierAssembled, .eligibilityRequested]) = "" := by decide +kernel

/-- T-DCY-006, T-DCY-007, T-DCY-008, T-DCY-009, T-DCY-016. -/
@[gaimua_req "GM-RMD-008" "GM-RMD-009" "GM-RMD-010" "GM-RMD-011" "GM-RMD-105"]
theorem controls_plan :
    code (principals "GCA" "GCA" "K" "G" "P") = "F-DCY-PROPOSER-EXECUTED" ∧
    code (rebudget ⟨"v1", 10⟩ ⟨"v1", 20⟩) = "F-DCY-BUDGET-GROWN" ∧
    code (rebudget ⟨"v1", 10⟩ ⟨"v2", 20⟩) = "" ∧
    code (reportExhaustion "refuted") = "F-DCY-EXHAUSTION-INTERPRETED" ∧
    code (carryForward false [] []) = "F-DCY-FAILURE-DISCARDED" ∧
    code (nonEquivalence (.witnessed "" "c" "s") "non-equivalent") = "F-DCY-ABSENCE-AS-WITNESS" ∧
    code (nonEquivalence .inverseUnavailable "no-inverse") = "F-DCY-INVERSE-DENIED" ∧
    code (roleAct "GCA" "execute-own-cover") = "F-DCY-PROPOSER-EXECUTED" ∧
    code (roleAct "DDA" "alter-cover") = "F-GAT-WRITER-UNAUTHORISED" ∧
    code (roleAct "GMUS" "promote") = "F-GAT-SELF-PROMOTION" := by decide +kernel

/-- T-DCY-002, T-DCY-010, T-DCY-011, T-DCY-012, T-DCY-013, T-DCY-014, T-DCY-015. -/
@[gaimua_req "GM-RMD-004" "GM-RMD-012" "GM-RMD-013" "GM-RMD-014" "GM-RMD-015" "GM-RMD-016" "GM-RMD-017"]
theorem controls_campaign :
    code (negativeFact .transportEquivalence) = "F-ENG-TRANSPORT-AS-EQUIVALENCE" ∧
    code (negativeFact .eligibilityPromotes) = "F-PRO-ELIGIBILITY-AS-AUTHORIZATION" ∧
    code (propose ⟨"g", "d1", "r", ["m"], []⟩ ⟨"g", "d2", "r", ["m"], []⟩ ["x"] "") = "F-DCY-PREDECESSOR-MUTATED" ∧
    code (propose ⟨"g", "d", "r", ["m"], []⟩ ⟨"g", "d", "r", ["m"], []⟩ ["m"] "") = "F-DCY-RELABELLED-REPEAT" ∧
    code (closeCampaign ["g1", "g2"] [("g1", "proof")] representation false) = "F-DCY-CLOSURE-INCOMPLETE" ∧
    code (conclude "recursion-depth") = "F-DCY-CLOSURE-AS-RESULT" ∧
    code (conclude "evaluator-consensus") = "F-DCY-CLOSURE-AS-RESULT" ∧
    code (admitChild ⟨"p", "d", "r", [], ["a"]⟩ ⟨"c", "e", "r", [], ["b"]⟩ []) = "F-DCY-INHERITED-AUTHORITY" ∧
    code (generationAct "relax-checker") = "F-DCY-SELF-REWRITE" ∧
    code (gainJudgment false "" "s" "e") = "F-DCY-GAIN-UNBENCHMARKED" := by decide +kernel

end GaiMua.Cycle
