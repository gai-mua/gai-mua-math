module

public import GaiMua.Core.Status.Code

/-!
# The migration gate (Chapter 27; Chapter 5; [S01, Vol. IV, §4.3, p. 9828]; [S01, Vol. V, Ch. 6, p. 11943])

The epistemic state of an artifact is written only by this procedure. It evaluates the eight steps of §27.4 in
order and stops at the first failure with a refusal naming the step and the failure identifier; step 8 (the record)
is unconditional, and is carried out by the caller on the returned decision together with the request it decided.

The theorems below are the gate's guarantees:

* `gate_granted_rule` — a granted transition is named by the policy in force (`[GM-PRM-014]`: default refusal);
* `gate_granted_evidence` — every evidence kind the rule requires is present, current at the request's epoch,
  produced independently of the subject's producer and covering the use scope (`[GM-PRM-005]`–`[GM-PRM-008]`);
* `gate_granted_bound` — the target status is admissible from every admitted dependency's status, so the bound is
  computed from the closure and never from the requester (`[GM-PRM-016]`, `[GM-STS-003]`);
* `gate_granted_E_authorised` — a transition to `E` carries a human authorisation over the subject's digest
  (`[GM-PRM-002]`);
* `gate_binding_first`, `gate_empty_policy_refuses` — the order of the steps, and refusal by default;
* `evidence_edge_preserves_status` — adding evidence does not change a status; only an applied grant does
  ([S01, Vol. V, Proposition 10.1, p. 11979], `[GM-PRM-027]`).
-/

@[expose] public section

namespace GaiMua.Gate

open Status

/-- An evidence item offered to the gate. -/
structure Evidence where
  kind : String
  producer : String
  epoch : Nat
  /-- the six separation dimensions of the independence record, `true` when separated -/
  separated : List (String × Bool)
  attestedBy : String
  coveredScope : List String
  deriving Inhabited

/-- One admitted dependency of the subject, as resolved from the dependency closure. -/
structure Dependency where
  ref : String
  status : Status
  quarantined : Bool

structure Rule where
  fromStatus : Status
  toStatus : Status
  requires : List String

structure Policy where
  policyId : String
  epoch : Nat
  rules : List Rule

/-- A human authorisation, as verified by the signing root: who signed and over which digest. -/
structure Authorisation where
  principalKind : String
  digest : String
  signatureVerified : Bool

structure Request where
  subject : String
  subjectDigest : String
  subjectProducer : String
  fromStatus : Status
  toStatus : Status
  epoch : Nat
  /-- the result of the constitutional-binding validation of step 1, `none` when it passed -/
  bindingFailure : Option String
  useScope : List String
  closureComplete : Bool
  closure : List Dependency
  authorisation : Option Authorisation

inductive Decision where
  | granted (rule : Rule) (bound : Status)
  | refused (step : String) (code : String) (detail : String)
  | deferred (reason : String)

def Decision.isGranted : Decision → Bool
  | .granted _ _ => true
  | _ => false

/-- The six dimensions of `[GM-KER-017]`; independence requires every one to be separated. -/
def dimensions : List String :=
  ["executable_version", "mutable_state", "evaluation_data", "credentials", "execution_domain",
   "institutional_responsibility"]

/-- Independence of an evidence producer from the subject's producer: a different principal, all six dimensions
recorded and separated, attested by a third party that is neither of the two (`[GM-KER-017]`, `[GM-KER-018]`). -/
def independent (subjectProducer : String) (ev : Evidence) : Bool :=
  ev.producer != subjectProducer &&
  dimensions.all (fun d => ev.separated.lookup d == some true) &&
  ev.attestedBy != ev.producer && ev.attestedBy != subjectProducer && !ev.attestedBy.isEmpty

def covers (ev : Evidence) (use : List String) : Bool := use.all fun s => ev.coveredScope.contains s

/-- The first dimension on which independence fails, for the refusal. -/
def sharedDimension (subjectProducer : String) (ev : Evidence) : String :=
  if ev.producer == subjectProducer then "principal"
  else match dimensions.find? (fun d => ev.separated.lookup d != some true) with
    | some d => d
    | none => "attestation"

/-- The status bound computed from the closure: the composition of the dependencies' statuses. -/
def bound (deps : List Dependency) : Status := Status.compose (deps.map (·.status))

/-- Step 4 for one required kind. -/
def checkKind (req : Request) (evs : List Evidence) (k : String) : Option (String × String × String) :=
  let cands := evs.filter (·.kind == k)
  if cands.isEmpty then some ("4a", "F-GAT-EVIDENCE-ABSENT", s!"no evidence of kind {k}") else
  let cur := cands.filter (·.epoch == req.epoch)
  if cur.isEmpty then some ("4b", "F-GAT-EVIDENCE-STALE", s!"the {k} evidence was produced under another epoch") else
  let ind := cur.filter (independent req.subjectProducer)
  if ind.isEmpty then
    some ("4c", "F-GAT-EVIDENCE-DEPENDENT",
      s!"the {k} evidence is not independent of {req.subjectProducer}: {sharedDimension req.subjectProducer cur.head!}")
  else if ind.any (covers · req.useScope) then none
  else some ("4d", "F-GAT-SCOPE-NARROWER", s!"the {k} evidence does not cover the use scope")

def firstKindFailure (req : Request) (evs : List Evidence) : List String → Option (String × String × String)
  | [] => none
  | k :: ks =>
    match checkKind req evs k with
    | some f => some f
    | none => firstKindFailure req evs ks

abbrev G := Except (String × String × String)

def authorised (req : Request) : Bool :=
  match req.authorisation with
  | some a => a.principalKind == "human" && a.digest == req.subjectDigest && a.signatureVerified
  | none => false

def step1 (req : Request) : G Unit :=
  match req.bindingFailure with
  | some code => .error ("1", code, "the constitutional binding of the request did not validate")
  | none => .ok ()

def step2 (policy : Option Policy) (req : Request) : G Policy :=
  match policy with
  | none => .error ("2", "F-GAT-POLICY-ABSENT", "no transition policy is in force")
  | some p =>
    if p.epoch == req.epoch then .ok p
    else .error ("2", "F-GAT-POLICY-ABSENT", "the policy is not in force at the request's epoch")

def step3 (p : Policy) (req : Request) : G Rule :=
  match p.rules.find? (fun r => r.fromStatus == req.fromStatus && r.toStatus == req.toStatus) with
  | some r => .ok r
  | none => .error ("3", "F-GAT-TRANSITION-UNNAMED",
      s!"the policy names no rule for {req.fromStatus.toWire} → {req.toStatus.toWire}")

def step4 (req : Request) (evs : List Evidence) (r : Rule) : G Unit :=
  match firstKindFailure req evs r.requires with
  | some f => .error f
  | none => .ok ()

def step5 (req : Request) : G Unit :=
  if req.closureComplete && !(req.closure.any (·.quarantined)) then .ok ()
  else .error ("5", "F-GAT-CLOSURE-INCOMPLETE", "the dependency closure is incomplete or contains a quarantined key")

def step6 (req : Request) : G Status :=
  if Status.adm req.toStatus (bound req.closure) then .ok (bound req.closure)
  else .error ("6", "F-GAT-COMPOSITION-STRENGTHENED",
    s!"the target {req.toStatus.toWire} exceeds the bound {(bound req.closure).toWire} computed from the closure")

def step7 (req : Request) : G Unit :=
  if req.toStatus != E || authorised req then .ok ()
  else .error ("7", "F-GAT-AUTHORISATION-ABSENT", "a transition to E lacks a verified human signature over the digest")

/-- Steps 1 to 7, in order; the first failure is the result. -/
def run (policy : Option Policy) (req : Request) (evs : List Evidence) : G (Rule × Status) := do
  step1 req
  let p ← step2 policy req
  let r ← step3 p req
  step4 req evs r
  step5 req
  let b ← step6 req
  step7 req
  return (r, b)

/-- The gate's decision. Step 8, the record, is made by the caller on the decision. -/
@[gaimua_req "GM-PRM-012" "GM-PRM-014" "GM-PRM-015" "GM-PRM-016" "GM-PRM-005"]
def decide (policy : Option Policy) (req : Request) (evs : List Evidence) : Decision :=
  match run policy req evs with
  | .ok (r, b) => .granted r b
  | .error (s, c, d) => .refused s c d

/-! ## Guarantees -/

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {v : β} (h : (x >>= f) = .ok v) :
    ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem step1_ok {req : Request} (h : step1 req = .ok ()) : req.bindingFailure = none := by
  unfold step1 at h
  split at h
  · cases h
  · assumption

theorem step2_ok {pol : Option Policy} {req : Request} {p : Policy} (h : step2 pol req = .ok p) :
    pol = some p ∧ p.epoch = req.epoch := by
  unfold step2 at h
  split at h
  · cases h
  · split at h
    · rename_i he; cases h; exact ⟨rfl, by simpa using he⟩
    · cases h

theorem step3_ok {p : Policy} {req : Request} {r : Rule} (h : step3 p req = .ok r) :
    r ∈ p.rules ∧ r.fromStatus = req.fromStatus ∧ r.toStatus = req.toStatus := by
  unfold step3 at h
  split at h
  · rename_i r' hf
    cases h
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨List.mem_of_find?_eq_some hf, hp.1, hp.2⟩
  · cases h

theorem firstKindFailure_none (req : Request) (evs : List Evidence) :
    ∀ ks : List String, firstKindFailure req evs ks = none → ∀ k ∈ ks, checkKind req evs k = none := by
  intro ks
  induction ks with
  | nil => intro _ k h; cases h
  | cons k ks ih =>
    intro h k' hk'
    cases hc : checkKind req evs k with
    | some f => simp [firstKindFailure, hc] at h
    | none =>
      have h' : firstKindFailure req evs ks = none := by simpa [firstKindFailure, hc] using h
      rcases List.mem_cons.mp hk' with rfl | ht
      · exact hc
      · exact ih h' k' ht

/-- When `checkKind` passes, some evidence of that kind is current, independent and covering. -/
theorem checkKind_none (req : Request) (evs : List Evidence) (k : String) (h : checkKind req evs k = none) :
    ∃ ev ∈ evs, ev.kind = k ∧ ev.epoch = req.epoch ∧ independent req.subjectProducer ev = true ∧
      covers ev req.useScope = true := by
  unfold checkKind at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i hany
          obtain ⟨ev, hev, hcov⟩ := List.any_eq_true.mp hany
          obtain ⟨h1m, h1i⟩ := List.mem_filter.mp hev
          obtain ⟨h2m, h2e⟩ := List.mem_filter.mp h1m
          obtain ⟨h3m, h3k⟩ := List.mem_filter.mp h2m
          exact ⟨ev, h3m, by simpa using h3k, by simpa using h2e, h1i, hcov⟩
        · cases h

theorem step4_ok {req : Request} {evs : List Evidence} {r : Rule} (h : step4 req evs r = .ok ()) :
    ∀ k ∈ r.requires, ∃ ev ∈ evs, ev.kind = k ∧ ev.epoch = req.epoch ∧
      independent req.subjectProducer ev = true ∧ covers ev req.useScope = true := by
  unfold step4 at h
  split at h
  · cases h
  · rename_i hn
    intro k hk
    exact checkKind_none req evs k (firstKindFailure_none req evs _ hn k hk)

theorem step5_ok {req : Request} (h : step5 req = .ok ()) :
    req.closureComplete = true ∧ ∀ d ∈ req.closure, d.quarantined = false := by
  unfold step5 at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hc
    exact ⟨hc.1, fun d hd => by simpa using hc.2 d hd⟩
  · cases h

theorem step6_ok {req : Request} {b : Status} (h : step6 req = .ok b) :
    b = bound req.closure ∧ Status.adm req.toStatus b = true := by
  unfold step6 at h
  split at h
  · rename_i ha; cases h; exact ⟨rfl, ha⟩
  · cases h

theorem step7_ok {req : Request} (h : step7 req = .ok ()) : req.toStatus = E → authorised req = true := by
  unfold step7 at h
  split at h
  · rename_i hc
    intro hE
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hc
    rcases hc with hc | hc
    · exact absurd hE hc
    · exact hc
  · cases h

/-- Everything a grant rests on, step by step. -/
theorem run_ok {pol : Option Policy} {req : Request} {evs : List Evidence} {r : Rule} {b : Status}
    (h : run pol req evs = .ok (r, b)) :
    req.bindingFailure = none ∧
    (∃ p, pol = some p ∧ p.epoch = req.epoch ∧ r ∈ p.rules ∧ r.fromStatus = req.fromStatus ∧
      r.toStatus = req.toStatus) ∧
    (∀ k ∈ r.requires, ∃ ev ∈ evs, ev.kind = k ∧ ev.epoch = req.epoch ∧
      independent req.subjectProducer ev = true ∧ covers ev req.useScope = true) ∧
    (req.closureComplete = true ∧ ∀ d ∈ req.closure, d.quarantined = false) ∧
    (b = bound req.closure ∧ Status.adm req.toStatus b = true) ∧
    (req.toStatus = E → authorised req = true) := by
  unfold run at h
  obtain ⟨u1, h1, h⟩ := bind_ok h
  obtain ⟨p, h2, h⟩ := bind_ok h
  obtain ⟨r', h3, h⟩ := bind_ok h
  obtain ⟨u4, h4, h⟩ := bind_ok h
  obtain ⟨u5, h5, h⟩ := bind_ok h
  obtain ⟨b', h6, h⟩ := bind_ok h
  obtain ⟨u7, h7, h⟩ := bind_ok h
  cases u1; cases u4; cases u5; cases u7
  have hrb : (r', b') = (r, b) := by
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact h
  cases hrb
  obtain ⟨hp1, hp2⟩ := step2_ok h2
  obtain ⟨hr1, hr2, hr3⟩ := step3_ok h3
  exact ⟨step1_ok h1, ⟨p, hp1, hp2, hr1, hr2, hr3⟩, step4_ok h4, step5_ok h5, step6_ok h6, step7_ok h7⟩

theorem decide_granted {pol : Option Policy} {req : Request} {evs : List Evidence} {r : Rule} {b : Status}
    (h : decide pol req evs = .granted r b) : run pol req evs = .ok (r, b) := by
  unfold decide at h
  split at h
  · rename_i r' b' hrun; cases h; exact hrun
  · cases h

/-- A granted transition is named by the policy in force: the default is refusal. -/
@[gaimua_req "GM-PRM-014"]
theorem gate_granted_rule (pol : Option Policy) (req : Request) (evs : List Evidence) (r : Rule) (b : Status)
    (h : decide pol req evs = .granted r b) :
    ∃ p, pol = some p ∧ p.epoch = req.epoch ∧ r ∈ p.rules ∧ r.fromStatus = req.fromStatus ∧
      r.toStatus = req.toStatus :=
  (run_ok (decide_granted h)).2.1

/-- Every evidence kind a granted rule requires is present, current, independent and covering. -/
@[gaimua_req "GM-PRM-005" "GM-PRM-006" "GM-PRM-007" "GM-PRM-008"]
theorem gate_granted_evidence (pol : Option Policy) (req : Request) (evs : List Evidence) (r : Rule) (b : Status)
    (h : decide pol req evs = .granted r b) :
    ∀ k ∈ r.requires, ∃ ev ∈ evs, ev.kind = k ∧ ev.epoch = req.epoch ∧
      independent req.subjectProducer ev = true ∧ covers ev req.useScope = true :=
  (run_ok (decide_granted h)).2.2.1

/-- A grant requires a complete, unquarantined dependency closure. -/
@[gaimua_req "GM-PRM-007"]
theorem gate_granted_closure (pol : Option Policy) (req : Request) (evs : List Evidence) (r : Rule) (b : Status)
    (h : decide pol req evs = .granted r b) :
    req.closureComplete = true ∧ ∀ d ∈ req.closure, d.quarantined = false :=
  (run_ok (decide_granted h)).2.2.2.1

/-- A granted target status is admissible from the bound the gate computes from the closure, hence from every
admitted dependency's status: the conclusion is never stronger than its weakest premise. -/
@[gaimua_req "GM-PRM-016" "GM-STS-003"]
theorem gate_granted_bound (pol : Option Policy) (req : Request) (evs : List Evidence) (r : Rule) (b : Status)
    (h : decide pol req evs = .granted r b) :
    b = bound req.closure ∧ req.toStatus ≤ b ∧ ∀ d ∈ req.closure, req.toStatus ≤ d.status := by
  obtain ⟨hb, hadm⟩ := (run_ok (decide_granted h)).2.2.2.2.1
  have hle : req.toStatus ≤ bound req.closure := by rw [← hb]; exact hadm
  refine ⟨hb, by rw [hb]; exact hle, ?_⟩
  intro d hd
  exact Status.le_trans' _ _ _ hle (Status.compose_le _ d.status (List.mem_map_of_mem hd))

/-- A transition to `E` is granted only on a verified human signature over the subject's digest. -/
@[gaimua_req "GM-PRM-002"]
theorem gate_granted_E_authorised (pol : Option Policy) (req : Request) (evs : List Evidence) (r : Rule) (b : Status)
    (h : decide pol req evs = .granted r b) (hE : req.toStatus = E) :
    ∃ a, req.authorisation = some a ∧ a.principalKind = "human" ∧ a.digest = req.subjectDigest ∧
      a.signatureVerified = true := by
  have ha := (run_ok (decide_granted h)).2.2.2.2.2 hE
  unfold authorised at ha
  split at ha
  · rename_i a hsome
    simp only [Bool.and_eq_true, beq_iff_eq] at ha
    exact ⟨a, hsome, ha.1.1, ha.1.2, ha.2⟩
  · cases ha

/-- A request whose binding failed is refused at step 1, whatever else it carries. -/
@[gaimua_req "GM-PRM-015"]
theorem gate_binding_first (pol : Option Policy) (req : Request) (evs : List Evidence) (code : String)
    (h : req.bindingFailure = some code) :
    decide pol req evs = .refused "1" code "the constitutional binding of the request did not validate" := by
  unfold decide run step1
  simp [h, bind, Except.bind]

/-- With no rule in the policy, nothing is granted. -/
@[gaimua_req "GM-PRM-014"]
theorem gate_empty_policy_refuses (pid : String) (e : Nat) (req : Request) (evs : List Evidence) :
    (decide (some ⟨pid, e, []⟩) req evs).isGranted = false := by
  cases h : decide (some ⟨pid, e, []⟩) req evs with
  | granted r b =>
    obtain ⟨p, hp, _, hr, _⟩ := gate_granted_rule _ _ _ _ _ h
    cases hp
    simp at hr
  | refused => rfl
  | deferred => rfl

/-! ## The status ledger: evidence does not promote -/

/-- Events of the status ledger of one artifact. -/
inductive Event where
  | evidenceAdded (kind : String)
  | applied (d : Decision) (target : Status)

/-- The status after a sequence of events: only an applied grant changes it. -/
def statusAfter (s : Status) : List Event → Status
  | [] => s
  | .evidenceAdded _ :: es => statusAfter s es
  | .applied d t :: es => statusAfter (if d.isGranted then t else s) es

/-- Adding a validated evidence edge does not by itself change the artifact's status. -/
@[gaimua_req "GM-PRM-027"]
theorem evidence_edge_preserves_status (s : Status) (k : String) (es : List Event) :
    statusAfter s (.evidenceAdded k :: es) = statusAfter s es := rfl

/-- A ledger of evidence events alone leaves the status where it was. -/
@[gaimua_req "GM-PRM-027"]
theorem evidence_only_preserves_status (s : Status) (ks : List String) :
    statusAfter s (ks.map Event.evidenceAdded) = s := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simpa [statusAfter] using ih

end GaiMua.Gate
