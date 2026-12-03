module

public import GaiMua.Core.Universe.Boundary
public import GaiMua.Core.Kernel.Context

/-!
# Chapter 43: TRE, the twin engine

* **Two halves, separated by capability** (`[GM-TRE-008]`, `[GM-TRE-045]`). TNCA proposes worlds; TNRA compiles,
  routes and executes. A capability outside a half's set is refused, and neither half may admit a world or write a
  status (`authorize_sound`). An execution runs in the world it was compiled in, at every step, and is reported
  against it (`checkExecution_sound`).
* **Decompositions** (`[GM-TRE-046]`). A decomposition is called a cover, localization, restriction, overlap or
  descent only when the world supplies the structure; a cover is checked by L0 to be a covering family of the world's
  context site (`Context.covers`); anything else is recorded as a partition (`decompose_sound`).
* **Kernel steps** (`[GM-TRE-051]`). Each localization, gluing, transport or obstruction step records the layer of
  Part IV called and the conformance hash of the kernel that answered (`checkSteps_sound`).
* **Authority is acyclic** (`[GM-TRE-010]`). Data edges may cycle; authority edges carry a rank certificate, strictly
  increasing along every authority edge, so the authority graph has no cycle (`no_authority_cycle`). An admitted
  successor never validates its motivating obstruction.
* **Campaigns** (`[GM-TRE-009]`, `[GM-TRE-047]`, `[GM-TRE-011]`). Campaign state is the fold of the declaration, the
  task graph and the append-only events; it has no epistemic field, and an event writing a status is refused. The fold
  keeps the target, never decreases the consumed budget, and keeps every outcome and evidence class
  (`run_target`, `run_budget_monotone`, `run_outcomes_kept`). Replay equals the recorded state or is refused. A
  ledger lists every task with its outcome; completion concludes nothing; agreement, multiple routes and resolution
  are not evidence.
-/

@[expose] public section

namespace GaiMua.Universe.Twin

open Check Identity Universe

/-! ## §43.1 Capabilities -/

inductive Half where
  | tnca | tnra
  deriving DecidableEq, Repr

def Half.tag : Half → String
  | .tnca => "TNCA" | .tnra => "TNRA"

inductive Capability where
  | proposeWorld | compileTask | route | execute | admitWorld | writeStatus | publish
  deriving DecidableEq, Repr

def Capability.tag : Capability → String
  | .proposeWorld => "propose-world" | .compileTask => "compile-task" | .route => "route" | .execute => "execute"
  | .admitWorld => "admit-world" | .writeStatus => "write-status" | .publish => "publish"

def Capability.ofTag? (s : String) : Option Capability :=
  [Capability.proposeWorld, .compileTask, .route, .execute, .admitWorld, .writeStatus, .publish].find? (·.tag == s)

/-- "TNCA proposes only; TNRA compiles, routes, and executes only." -/
def Half.caps : Half → List Capability
  | .tnca => [.proposeWorld]
  | .tnra => [.compileTask, .route, .execute]

@[gaimua_req "GM-TRE-008"]
def authorize (h : Half) (c : Capability) : J Unit := do
  req (c != .admitWorld && c != .writeStatus && c != .publish) "F-TRE-ENGINE-ADMITS" "capability"
    s!"{h.tag} may not {c.tag}: admission, status and publication belong to independent authorities"
  req (h.caps.contains c) "F-TRE-HALVES-MERGED" "capability" s!"{c.tag} is not a capability of {h.tag}"

@[gaimua_req "GM-TRE-008"]
theorem authorize_sound (h : Half) (c : Capability) (hok : authorize h c = .ok ()) :
    c ∈ h.caps ∧ c ≠ .admitWorld ∧ c ≠ .writeStatus := by
  unfold authorize at hok
  obtain ⟨h1, h2⟩ := req_bind_ok hok
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
  exact ⟨List.contains_iff_mem.mp (req_ok h2), h1.1.1, h1.1.2⟩

/-- No capability is shared by the halves. -/
@[gaimua_req "GM-TRE-008"]
theorem halves_disjoint (c : Capability) : ¬ (c ∈ Half.tnca.caps ∧ c ∈ Half.tnra.caps) := by
  cases c <;> simp [Half.caps]

/-- An execution: the world it was compiled in, the world of each step, the world it is reported against. -/
structure Execution where
  compiled : String × String
  steps : List (String × String)
  reported : String × String
  deriving DecidableEq, Repr

@[gaimua_req "GM-TRE-045"]
def checkExecution (e : Execution) : J Unit := do
  req (e.steps.all (· == e.compiled)) "F-TRE-WORLD-CHANGED-MIDRUN" "world"
    "the world of a task does not change during its execution"
  req (e.reported == e.compiled) "F-TRE-WORLD-CHANGED-MIDRUN" "reported_world"
    "a result is reported against the world the task was compiled in"

@[gaimua_req "GM-TRE-045"]
theorem checkExecution_sound (e : Execution) (h : checkExecution e = .ok ()) :
    (∀ w ∈ e.steps, w = e.compiled) ∧ e.reported = e.compiled := by
  unfold checkExecution at h
  obtain ⟨h1, h2⟩ := req_bind_ok h
  exact ⟨fun w hw => by simpa using List.all_eq_true.mp h1 w hw, by simpa using req_ok h2⟩

/-! ## §43.2 Decompositions and kernel steps -/

inductive Label where
  | cover | localization | restriction | overlap | descent | partition
  deriving DecidableEq, Repr

def Label.ofTag? : String → Option Label
  | "cover" => some .cover | "localization" => some .localization | "restriction" => some .restriction
  | "overlap" => some .overlap | "descent" => some .descent | "partition" => some .partition | _ => none

/-- What the world supplies: its context site (as contexts), and whether it supplies descent data. -/
structure Supplied where
  contexts : Option (List (List Nat))
  descent : Bool
  deriving DecidableEq, Repr

/-- A decomposition of a context into parts, under a label. A cover is a covering family in the sense of L0: the
union of the parts is the context, every part a context of the site. -/
@[gaimua_req "GM-TRE-046"]
def decompose (w : Supplied) (label : Label) (context : List Nat) (parts : List (List Nat)) : J Label :=
  match label with
  | .partition => .ok .partition
  | .descent =>
    if w.descent then .ok .descent
    else refuse "F-TRE-PARTITION-AS-COVER" "label" "the world supplies no descent structure; record a partition"
  | l => match w.contexts with
    | none => refuse "F-TRE-PARTITION-AS-COVER" "label" "the world supplies no site; record a partition"
    | some cs =>
      if parts.all cs.contains && cs.contains context && Context.covers context parts then .ok l
      else refuse "F-TRE-PARTITION-AS-COVER" "parts" "the parts are not a covering family of the world's site (L0)"

/-- A decomposition recorded as anything but a partition or descent is a covering family of a site the world
supplies, as L0 decides. -/
@[gaimua_req "GM-TRE-046"]
theorem decompose_sound (w : Supplied) (l : Label) (c : List Nat) (ps : List (List Nat)) (r : Label)
    (h : decompose w l c ps = .ok r) (hl : r ≠ .partition) (hd : r ≠ .descent) :
    ∃ cs, w.contexts = some cs ∧ Context.covers c ps = true ∧ ∀ p ∈ ps, p ∈ cs := by
  unfold decompose at h
  split at h
  · cases h; exact absurd rfl hl
  · split at h
    · cases h; exact absurd rfl hd
    · simp [refuse] at h
  · split at h
    · simp [refuse] at h
    · rename_i cs hcs
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
        exact ⟨cs, hcs, hc.2, hc.1.1⟩
      · simp [refuse] at h

/-- A kernel step of a campaign, as recorded in its ledger. -/
structure Step where
  op : Op
  layer : Option String
  conformance : Option String
  deriving DecidableEq, Repr

@[gaimua_req "GM-TRE-051"]
def checkStep (kernelHash : String) (s : Step) : J Unit :=
  match s.layer with
  | none => refuse "F-TRE-KERNEL-STEP-UNRECORDED" "layer" s!"the {s.op.tag} step records no kernel layer"
  | some l => do
    req (s.op.layers.contains l) "F-TRE-KERNEL-STEP-UNRECORDED" "layer" s!"{l} does not compute {s.op.tag}"
    req (s.conformance == some kernelHash) "F-TRE-KERNEL-STEP-UNRECORDED" "conformance_hash"
      "the step records the conformance hash of the kernel that answered"

@[gaimua_req "GM-TRE-051"]
def checkSteps (kernelHash : String) (ss : List Step) : J Unit := ss.forM (checkStep kernelHash)

@[gaimua_req "GM-TRE-051"]
theorem checkSteps_sound (k : String) (ss : List Step) (h : checkSteps k ss = .ok ()) :
    ∀ s ∈ ss, ∃ l, s.layer = some l ∧ s.op.layers.contains l = true ∧ s.conformance = some k := by
  intro s hs
  have := forM_ok ss (checkStep k) h s hs
  unfold checkStep at this
  cases hl : s.layer with
  | none => simp [hl, refuse] at this
  | some l =>
    simp only [hl] at this
    obtain ⟨h1, h2⟩ := req_bind_ok this
    exact ⟨l, rfl, h1, by simpa using req_ok h2⟩

/-! ## §43.3 Data may cycle; authority may not -/

inductive EdgeKind where
  | data | authority
  deriving DecidableEq, Repr

structure Edge where
  src : String
  tgt : String
  kind : EdgeKind
  deriving DecidableEq, Repr

/-- A path along authority edges. -/
inductive AuthPath (es : List Edge) : String → String → Prop where
  | edge (e : Edge) (he : e ∈ es) (hk : e.kind = .authority) : AuthPath es e.src e.tgt
  | trans {a b c : String} : AuthPath es a b → AuthPath es b c → AuthPath es a c

def rankOf (rank : List (String × Nat)) (n : String) : Nat := (rank.lookup n).getD 0

/-- A rank certificate: the rank strictly increases along every authority edge. Data edges are not constrained. -/
@[gaimua_req "GM-TRE-010"]
def checkAuthority (es : List Edge) (rank : List (String × Nat)) : J Unit :=
  req (es.all fun e => e.kind == .data || rankOf rank e.src < rankOf rank e.tgt) "F-TRE-AUTHORITY-CYCLE" "authority"
    "authority cycles between the halves"

theorem rank_lt (es : List Edge) (rank : List (String × Nat))
    (hr : ∀ e ∈ es, e.kind = .authority → rankOf rank e.src < rankOf rank e.tgt) {a b : String}
    (p : AuthPath es a b) : rankOf rank a < rankOf rank b := by
  induction p with
  | edge e he hk => exact hr e he hk
  | trans _ _ ih1 ih2 => omega

/-- An accepted authority graph has no cycle. -/
@[gaimua_req "GM-TRE-010"]
theorem no_authority_cycle (es : List Edge) (rank : List (String × Nat)) (h : checkAuthority es rank = .ok ())
    (a : String) : ¬ AuthPath es a a := by
  intro p
  have hr : ∀ e ∈ es, e.kind = .authority → rankOf rank e.src < rankOf rank e.tgt := by
    intro e he hk
    have := List.all_eq_true.mp (req_ok h) e he
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rcases this with h1 | h1
    · rw [hk] at h1; cases h1
    · exact h1
  have := rank_lt es rank hr p
  omega

/-- An admitted successor world does not validate the obstruction that motivated it. -/
@[gaimua_req "GM-TRE-010"]
def validateObstruction (byAdmission : Bool) : J Unit :=
  req (!byAdmission) "F-TRE-OBSTRUCTION-VALIDATED" "obstruction"
    "an admitted successor world is not evidence for the obstruction that motivated it"

/-! ## §43.4 The campaign runtime -/

/-- The six outcomes of a task. -/
def outcomes : List String := ["Success", "Counterexample", "Refusal", "Unknown", "Timeout", "InternalFailure"]

inductive Event where
  | outcome (task outcome : String)
  | obstruction (ref : String)
  | proposal (ref : String)
  | spend (amount : Nat)
  | evidence (ref cls : String)
  | writeStatus (status : String)
  deriving DecidableEq, Repr

/-- The campaign state: no epistemic field exists in it. -/
structure State where
  target : String
  tasks : List String
  outcomes : List (String × String)
  obstructions : List String
  proposals : List String
  consumed : Nat
  evidence : List (String × String)
  deriving DecidableEq, Repr

def State.init (target : String) (tasks : List String) : State := ⟨target, tasks, [], [], [], 0, []⟩

@[gaimua_req "GM-TRE-047"]
def apply (s : State) : Event → J State
  | .outcome t o => do
    req (s.tasks.contains t && outcomes.contains o) "F-TRE-LEDGER-INCOMPLETE" "task"
      s!"{t} is not a task of the graph, or {o} is not one of the six outcomes"
    .ok { s with outcomes := s.outcomes ++ [(t, o)] }
  | .obstruction r => .ok { s with obstructions := s.obstructions ++ [r] }
  | .proposal r => .ok { s with proposals := s.proposals ++ [r] }
  | .spend n => .ok { s with consumed := s.consumed + n }
  | .evidence r c => .ok { s with evidence := s.evidence ++ [(r, c)] }
  | .writeStatus st => refuse "F-TRE-RUNTIME-WRITES-STATUS" "status"
      s!"the campaign runtime does not write the epistemic status {st}"

/-- The campaign state at a revision: the fold of the declaration, the task graph and the events. -/
@[gaimua_req "GM-TRE-047"]
def run (target : String) (tasks : List String) (events : List Event) : J State :=
  events.foldlM apply (State.init target tasks)

theorem apply_inv (s s' : State) (e : Event) (h : apply s e = .ok s') :
    s'.target = s.target ∧ s.consumed ≤ s'.consumed ∧ s.outcomes <+: s'.outcomes ∧ s.evidence <+: s'.evidence := by
  cases e with
  | outcome t o =>
    obtain ⟨_, h⟩ := req_bind_ok h
    cases h; exact ⟨rfl, Nat.le_refl _, List.prefix_append _ _, List.prefix_refl _⟩
  | writeStatus st => simp [apply, refuse] at h
  | spend n => cases h; exact ⟨rfl, Nat.le_add_right _ _, List.prefix_refl _, List.prefix_refl _⟩
  | evidence r c => cases h; exact ⟨rfl, Nat.le_refl _, List.prefix_refl _, List.prefix_append _ _⟩
  | _ => cases h; exact ⟨rfl, Nat.le_refl _, List.prefix_refl _, List.prefix_refl _⟩

theorem foldlM_inv (es : List Event) : ∀ (s s' : State), es.foldlM apply s = .ok s' →
    s'.target = s.target ∧ s.consumed ≤ s'.consumed ∧ s.outcomes <+: s'.outcomes ∧ s.evidence <+: s'.evidence := by
  induction es with
  | nil => intro s s' h; cases h; exact ⟨rfl, Nat.le_refl _, List.prefix_refl _, List.prefix_refl _⟩
  | cons e es ih =>
    intro s s' h
    simp only [List.foldlM_cons] at h
    cases ha : apply s e with
    | error x => rw [ha] at h; cases h
    | ok s1 =>
      rw [ha] at h
      simp only [bind, Except.bind] at h
      obtain ⟨t1, c1, o1, e1⟩ := apply_inv s s1 e ha
      obtain ⟨t2, c2, o2, e2⟩ := ih s1 s' h
      exact ⟨t2.trans t1, Nat.le_trans c1 c2, o1.trans o2, e1.trans e2⟩

/-- The fold never changes the target. -/
@[gaimua_req "GM-TRE-047"]
theorem run_target (t : String) (ts : List String) (es : List Event) (s : State) (h : run t ts es = .ok s) :
    s.target = t := (foldlM_inv es _ s h).1

/-- Consumed budget is monotone along the events. -/
@[gaimua_req "GM-TRE-047"]
theorem run_budget_monotone (t : String) (ts : List String) (es es' : List Event) (s s' : State)
    (h : run t ts es = .ok s) (h' : run t ts (es ++ es') = .ok s') : s.consumed ≤ s'.consumed := by
  unfold run at h h'
  rw [List.foldlM_append, h] at h'
  simp only [bind, Except.bind] at h'
  exact (foldlM_inv es' s s' h').2.1

/-- Outcomes, failed siblings among them, and evidence with its class remain addressable: later events only append. -/
@[gaimua_req "GM-TRE-047"]
theorem run_outcomes_kept (t : String) (ts : List String) (es es' : List Event) (s s' : State)
    (h : run t ts es = .ok s) (h' : run t ts (es ++ es') = .ok s') :
    s.outcomes <+: s'.outcomes ∧ s.evidence <+: s'.evidence := by
  unfold run at h h'
  rw [List.foldlM_append, h] at h'
  simp only [bind, Except.bind] at h'
  exact (foldlM_inv es' s s' h').2.2

/-- Replay: the recorded state is the fold, or the record is refused. -/
@[gaimua_req "GM-TRE-047"]
def replay (t : String) (ts : List String) (es : List Event) (recorded : State) : J Unit := do
  let s ← run t ts es
  req (s == recorded) "F-TRE-RUNTIME-WRITES-STATUS" "state"
    "the recorded campaign state is not the fold of its declaration, graph and events"

/-- The ledger of a campaign (`Campaign`, §43.6). -/
structure Ledger where
  tasks : List String
  outcomes : List (String × String)
  obstructions : List String
  proposals : List String
  authorityEffect : String
  deriving DecidableEq, Repr

@[gaimua_req "GM-TRE-009"]
def checkLedger (l : Ledger) : J Unit := do
  req (l.tasks.all fun t => (l.outcomes.filter (·.1 == t)).length == 1) "F-TRE-LEDGER-INCOMPLETE" "outcomes"
    "every task attempted has exactly one outcome"
  req (l.outcomes.all fun (t, o) => l.tasks.contains t && outcomes.contains o) "F-TRE-LEDGER-INCOMPLETE" "tasks"
    "every outcome is of a task attempted, and one of the six"
  req (l.authorityEffect == "None") "F-TRE-CAMPAIGN-CONCLUDES" "authority_effect" "a campaign has authority effect None"

@[gaimua_req "GM-TRE-009"]
theorem checkLedger_sound (l : Ledger) (h : checkLedger l = .ok ()) :
    ∀ t ∈ l.tasks, (l.outcomes.filter (·.1 == t)).length = 1 := by
  unfold checkLedger at h
  intro t ht
  simpa using List.all_eq_true.mp (req_bind_ok h).1 t ht

/-- What a mathematical claim is offered on. -/
inductive Basis where
  | receipt (ref : String)
  | completion | halvesAgree | multipleRoutes | resolution
  deriving DecidableEq, Repr

@[gaimua_req "GM-TRE-009" "GM-TRE-011"]
def conclude : Basis → J Unit
  | .receipt r => req (!r.isEmpty) "F-TRE-ORCHESTRATION-AUTHORITY" "basis" "a claim rests on a receipt"
  | .completion => refuse "F-TRE-CAMPAIGN-CONCLUDES" "basis" "a campaign's completion concludes nothing"
  | .halvesAgree => refuse "F-TRE-ORCHESTRATION-AUTHORITY" "basis" "agreement between TNCA and TNRA is not evidence"
  | .multipleRoutes => refuse "F-TRE-ORCHESTRATION-AUTHORITY" "basis" "completion by several routes is not evidence"
  | .resolution => refuse "F-TRE-ORCHESTRATION-AUTHORITY" "basis"
      "the eventual resolution of a campaign's obstructions is not evidence for its method"

@[gaimua_req "GM-TRE-009" "GM-TRE-011"]
theorem conclude_sound (b : Basis) (h : conclude b = .ok ()) : ∃ r, b = .receipt r ∧ r ≠ "" := by
  cases b with
  | receipt r => exact ⟨r, rfl, by simpa using req_ok h⟩
  | _ => simp_all [conclude, refuse]

end GaiMua.Universe.Twin
