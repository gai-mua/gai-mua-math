module

public import GaiMua.Core.Universe.Boundary
public import GaiMua.Core.Universe.MinimalExtension

/-!
# Chapter 44: TNCA, authorship of worlds

* **Intake** (`[GM-TRE-057]`). Only a triaged obstruction or expressivity pressure opens the question of a new world;
  a language deficit is routed to GMLS; a crash, a resource limit, a stale cache and a missing locator are refused
  (`intake_sound`). The question it opens is the minimal one: for Horn worlds, `MinimalExtension.minimalExtension`
  answers it, after the obstruction is checked (`minimalQuestion_sound`).
* **Requests** (`[GM-TRE-012]`). A synthesis request binds predecessors, pressures, bounds and prohibited conclusions;
  a revision may narrow it or return it unsupported, never broaden it (`revise_sound`).
* **Change entries and distinctions** (`[GM-TRE-013]`, `[GM-TRE-014]`, `[GM-TRE-015]`, `[GM-TRE-016]`). Exactly one
  kind of ten, an unclassified effect recorded as unknown; solver logic never substitutes for the declared logic; the
  four size operations and seven locality claims are separate values; finite cells are not unrestricted coherence;
  numerical agreement yields no equality, reflection or recovery; two opposing maps are two maps, and each of the
  five witnesses of an equivalence is separate.
* **Operator selection** (`[GM-TRE-058]`). The audit covers all sixteen V1-FC and twelve V2-MT entries of the pinned
  registries ([S01, Vol. III, §26.3, p. 8477]); an omission or an unresolved entry blocks selection; the preservation
  audit partitions the declared property universe into preserved, lost, unknown and forbidden; similarity,
  proximity, frequency, prestige and confidence select nothing; the positive terminal is `SELECTED_FOR_SANDBOX`, which
  is neither application nor admission (`select_sound`).
* **Sandbox and dossier** (`[GM-TRE-017]`, `[GM-TRE-018]`, `[GM-TRE-019]`, `[GM-TRE-059]`). The sandbox reaches none of
  the four protected namespaces; a dossier keeps every scope and serialises only as a dossier; obligations discharged
  yield no consistency claim; a countermodel refutes only its target and scope; the four shortcuts are refused, and the
  five dispositions are kept apart.
* **Adjudication** (`[GM-TRE-020]`, `[GM-TRE-060]`). TNCA submits and never adjudicates; an exploration admission
  authorises only what it states, is not inherited by a changed candidate, and is no status.
-/

@[expose] public section

namespace GaiMua.Universe.Authoring

open Check Identity Universe

/-! ## §44.1 Intake -/

/-- The typed negative information of §24.3; only an obstruction or an expressivity pressure opens a world question. -/
inductive Negative where
  | absence | operationalFailure | contradiction | obstruction | counterexample | refutation | unsupportedScope
  | comparisonResidual | failedTransport | resourceExhaustion | expressivityPressure
  deriving DecidableEq, Repr

inductive Target where
  | world | language | both
  deriving DecidableEq, Repr

/-- A pressure as offered to TNCA. -/
structure Pressure where
  kind : Option Negative
  target : Option Target
  triaged : Bool
  cause : String
  deriving DecidableEq, Repr

/-- Where an accepted pressure goes. -/
inductive Route where
  | tnca | gmls | split
  deriving DecidableEq, Repr

def Target.route : Target → Route
  | .world => .tnca
  | .language => .gmls
  | .both => .split

def onlyObstructions : String :=
  "only an obstruction or an expressivity pressure, classified by its target, opens the question of a new world"

/-- The operational causes that are never pressure for a new world. -/
def operational : List String := ["crash", "resource-limit", "stale-cache", "missing-locator"]

@[gaimua_req "GM-TRE-057"]
def intake (p : Pressure) : J Route := do
  req (!operational.contains p.cause) "F-TNC-PRESSURE-UNTYPED" "cause"
    s!"a {p.cause} is not evidence that mathematics requires a new world"
  req p.triaged "F-TNC-PRESSURE-UNTYPED" "triage" "TNCA takes only an independently triaged input"
  match p.kind, p.target with
  | some .obstruction, some t | some .expressivityPressure, some t => .ok t.route
  | _, _ => refuse "F-TNC-PRESSURE-UNTYPED" "kind" onlyObstructions

/-- An accepted pressure is triaged, is an obstruction or expressivity pressure, and a language deficit goes to GMLS. -/
@[gaimua_req "GM-TRE-057"]
theorem intake_sound (p : Pressure) (r : Route) (h : intake p = .ok r) :
    p.triaged = true ∧ operational.contains p.cause = false ∧
      (p.kind = some .obstruction ∨ p.kind = some .expressivityPressure) ∧ (p.target = some .language → r = .gmls) := by
  unfold intake at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨h2, h⟩ := req_bind_ok h
  refine ⟨h2, by simpa using h1, ?_⟩
  split at h
  · rename_i t hk ht
    cases h
    exact ⟨.inl hk, fun hl => by rw [ht] at hl; cases hl; rfl⟩
  · rename_i t hk ht
    cases h
    exact ⟨.inr hk, fun hl => by rw [ht] at hl; cases hl; rfl⟩
  · simp [refuse] at h

open MinimalExtension in
/-- The minimal extension question on a Horn world: the obstruction is checked before any search. -/
@[gaimua_req "GM-TRE-057" "GM-TRE-012"]
def minimalQuestion (W : World) (q : Atom) (model : List Atom) (pool : List MinimalExtension.Rule) : J (Option (List MinimalExtension.Rule)) := do
  req (checkObstruction W.rules q model) "F-TNC-PRESSURE-UNTYPED" "obstruction"
    "the obstruction is not checked: the model is not closed under the rules or contains the obligation"
  .ok (minimalExtension W q pool)

open MinimalExtension in
/-- An answer is given only from a checked obstruction, and is a valid, minimal delta from the pool; "none" proves no
delta of the pool is valid. -/
@[gaimua_req "GM-TRE-057" "GM-TRE-012"]
theorem minimalQuestion_sound (W : World) (q : Atom) (m : List Atom) (P : List MinimalExtension.Rule)
    (r : Option (List MinimalExtension.Rule))
    (h : minimalQuestion W q m P = .ok r) :
    ¬ Derives W.rules q ∧ (∀ Δ, r = some Δ → Δ.Sublist P ∧ Valid W q Δ ∧ ∀ Δ₀, Δ₀.Sublist Δ → Valid W q Δ₀ → Δ₀ = Δ) ∧
      (r = none → ∀ Δ, Δ.Sublist P → ¬ Valid W q Δ) := by
  unfold minimalQuestion at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  cases h
  exact ⟨checkObstruction_sound _ _ _ h1, fun Δ hΔ => minimalExtension_sound W q P Δ hΔ,
    fun hn => minimalExtension_complete W q P hn⟩

/-! ## §44.2 Requests -/

/-- `SynthesisRequest` (§44.10), as received. -/
structure Request where
  predecessors : List String
  pressures : List String
  bound : Option Nat
  prohibited : Option (List String)
  deriving DecidableEq, Repr

@[gaimua_req "GM-TRE-012"]
def checkRequest (r : Request) : J Unit := do
  req (!r.predecessors.isEmpty) "F-TNC-REQUEST-UNBOUND" "predecessors" "a request binds its exact predecessors"
  req (!r.pressures.isEmpty) "F-TNC-REQUEST-UNBOUND" "pressures" "a request binds its pressures"
  req r.bound.isSome "F-TNC-REQUEST-UNBOUND" "bounds" "a request binds its bounds"
  req r.prohibited.isSome "F-TNC-REQUEST-UNBOUND" "prohibited_conclusions" "a request binds its prohibited conclusions"

/-- A revision narrows: the same predecessors, no new pressure, no larger bound, no prohibition dropped. -/
@[gaimua_req "GM-TRE-012"]
def revise (old new : Request) : J Unit := do
  checkRequest new
  req (new.predecessors == old.predecessors && new.pressures.all old.pressures.contains &&
      (match new.bound, old.bound with | some b, some a => b ≤ a | _, _ => false) &&
      (old.prohibited.getD []).all (new.prohibited.getD []).contains)
    "F-TNC-REQUEST-BROADENED" "request" "TNCA may narrow its request or return it unsupported, never broaden it"

@[gaimua_req "GM-TRE-012"]
theorem revise_sound (o n : Request) (h : revise o n = .ok ()) :
    n.predecessors = o.predecessors ∧ (∀ p ∈ n.pressures, p ∈ o.pressures) ∧
      (∀ x ∈ o.prohibited.getD [], x ∈ n.prohibited.getD []) := by
  unfold revise at h
  cases hc : checkRequest n with
  | error e => rw [hc] at h; cases h
  | ok u =>
    rw [hc] at h
    simp only [bind, Except.bind] at h
    have := req_ok h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at this
    exact ⟨this.1.1.1, this.1.1.2, this.2⟩

/-! ## §44.3–§44.6 Change entries and the four distinctions -/

def changeKinds : List String :=
  ["extension", "restriction", "replacement", "reindexing", "localization", "completion", "enrichment", "truncation",
   "forgetting", "unknown-effect"]

/-- A change entry carries exactly one kind of the ten; an effect the author cannot classify is `unknown-effect`. -/
@[gaimua_req "GM-TRE-013"]
def checkChange (kind : Option String) (subject witness : String) : J String :=
  match kind with
  | none => refuse "F-TNC-CHANGE-UNTYPED" "kind" "a change entry carries its kind"
  | some k => do
    req (changeKinds.contains k) "F-TNC-CHANGE-UNTYPED" "kind" s!"{k} is not one of the ten change kinds"
    req (!subject.isEmpty && !witness.isEmpty) "F-TNC-CHANGE-UNTYPED" "witness_ref"
      "a change entry names what it changes and its witness or open obligation"
    .ok k

@[gaimua_req "GM-TRE-013"]
theorem checkChange_sound (k : Option String) (s w r : String) (h : checkChange k s w = .ok r) :
    k = some r ∧ r ∈ changeKinds := by
  unfold checkChange at h
  cases k with
  | none => simp [refuse] at h
  | some k =>
    simp only at h
    obtain ⟨h1, h⟩ := req_bind_ok h
    obtain ⟨_, h⟩ := req_bind_ok h
    cases h
    exact ⟨rfl, List.contains_iff_mem.mp h1⟩

/-- A conclusion is in the world's declared logic, never in the backend solver's. -/
@[gaimua_req "GM-TRE-014"]
def conclusionLogic (declared used : String) : J Unit :=
  req (declared == used) "F-TNC-SOLVER-LOGIC" "logic" s!"a conclusion reached in {used} is not a conclusion in {declared}"

inductive SizeOp where
  | enlargement | resizing | skeletalRestriction | finiteMaterialisation
  deriving DecidableEq, Repr

inductive Locality where
  | coverRefinement | topologyRefinement | sheafCondition | descent | effectivity | hyperdescent | enoughPoints
  deriving DecidableEq, Repr

/-- A claim is supported by evidence of its own kind: no size operation stands for another, no locality claim for
another (descent is not effectivity). -/
@[gaimua_req "GM-TRE-014"]
def sizeClaim (claimed evidenced : SizeOp) : J Unit :=
  req (claimed == evidenced) "F-TNC-SIZE-CONFLATED" "size" "the four size operations are distinct"

@[gaimua_req "GM-TRE-014"]
def localityClaim (claimed evidenced : Locality) : J Unit :=
  req (claimed == evidenced) "F-TNC-LOCALITY-MERGED" "locality" "the seven locality claims are represented separately"

/-- Higher cells exhibited up to dimension `n` support coherence up to `n`; `none` asks for unrestricted coherence. -/
@[gaimua_req "GM-TRE-014"]
def coherenceClaim (exhibited : Nat) (claimed : Option Nat) : J Unit :=
  match claimed with
  | none => refuse "F-TNC-COHERENCE-UNBOUNDED" "coherence" "finite higher-cell data is not unrestricted higher coherence"
  | some m => req (m ≤ exhibited) "F-TNC-COHERENCE-UNBOUNDED" "coherence"
      s!"cells up to dimension {exhibited} do not support coherence up to {m}"

/-- Numerical agreement after a coefficient change supports a comparison over its range and nothing about objects. -/
@[gaimua_req "GM-TRE-015"]
def fromAgreement (claim : String) : J Unit :=
  req (claim == "comparison-over-range") "F-TNC-AGREEMENT-AS-EQUALITY" "claim"
    s!"numerical agreement after a coefficient change does not establish {claim}"

/-- The five witnesses an equivalence (with its adjunction data) requires; two opposing maps supply none of them. -/
def equivalenceWitnesses : List String := ["inverse", "adjunction", "unit", "counit", "round-trip-identity"]

/-- The witnesses not supplied, each an open obligation. -/
def missingWitnesses (witnesses : List (String × String)) : List String :=
  equivalenceWitnesses.filter fun w => !witnesses.any fun (k, r) => k == w && !r.isEmpty

/-- Claim an equivalence from two opposing maps and the witnesses supplied; the missing ones are returned as open
obligations when the claim is refused. -/
@[gaimua_req "GM-TRE-016"]
def claimEquivalence (forward backward : String) (witnesses : List (String × String)) : J Unit := do
  req (!forward.isEmpty && !backward.isEmpty) "F-TNC-MAPS-AS-EQUIVALENCE" "maps" "the two maps are named"
  req (missingWitnesses witnesses).isEmpty "F-TNC-MAPS-AS-EQUIVALENCE" "witnesses"
    s!"two opposing maps are two maps; open obligations: {missingWitnesses witnesses}"

@[gaimua_req "GM-TRE-016"]
theorem claimEquivalence_sound (f b : String) (ws : List (String × String)) (h : claimEquivalence f b ws = .ok ()) :
    ∀ w ∈ equivalenceWitnesses, ∃ r, (w, r) ∈ ws ∧ r ≠ "" := by
  unfold claimEquivalence at h
  obtain ⟨_, h⟩ := req_bind_ok h
  have hnil : missingWitnesses ws = [] := List.isEmpty_iff.mp (req_ok h)
  intro w hw
  have h2 := (List.filter_eq_nil_iff.mp hnil) w hw
  have h3 : (ws.any fun (k, r) => k == w && !r.isEmpty) = true := by simpa using h2
  obtain ⟨⟨k, r⟩, hm, hkr⟩ := List.any_eq_true.mp h3
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hkr
  obtain ⟨rfl, hr⟩ := hkr
  exact ⟨r, hm, by simpa using hr⟩

/-! ## §44.7 Operator selection -/

def foundationIds : List String := (List.range 16).map fun i => s!"V1-FC-{if i + 1 < 10 then "00" else "0"}{i + 1}"
def transformationIds : List String := (List.range 12).map fun i => s!"V2-MT-{if i + 1 < 10 then "00" else "0"}{i + 1}"

inductive Judgement where
  | applicable
  | notApplicable (reason : String)
  | unresolved
  deriving DecidableEq, Repr

/-- The terminals of operator selection ([S01, Vol. III, §26.5, p. 8480]). -/
inductive Terminal where
  | selectedForSandbox | ambiguous | rejected | unsupported | stale | outOfScope
  deriving DecidableEq, Repr

def Terminal.tag : Terminal → String
  | .selectedForSandbox => "SELECTED_FOR_SANDBOX" | .ambiguous => "AMBIGUOUS" | .rejected => "REJECTED"
  | .unsupported => "UNSUPPORTED" | .stale => "STALE" | .outOfScope => "OUT_OF_SCOPE"

/-- A selection request. -/
structure Selection where
  sourceWorld : String
  targetWorld : String
  registryEpoch : String
  audit : List (String × Judgement)
  properties : List String
  preserved : List String
  lost : List String
  unknown : List String
  forbidden : List String
  basis : String
  deriving DecidableEq, Repr

def partitionOk (s : Selection) : Bool :=
  let parts := s.preserved ++ s.lost ++ s.unknown ++ s.forbidden
  distinct parts && parts.all s.properties.contains && s.properties.all parts.contains

@[gaimua_req "GM-TRE-058"]
def select (s : Selection) : J Terminal := do
  req (!s.sourceWorld.isEmpty && !s.targetWorld.isEmpty && !s.registryEpoch.isEmpty) "F-TNC-OPERATOR-BY-VOCABULARY"
    "binding" "a selection binds the exact source and target worlds and the pinned registries"
  req (s.basis == "registry-audit") "F-TNC-OPERATOR-BY-VOCABULARY" "basis"
    s!"{s.basis} may order review; it selects nothing"
  req ((foundationIds ++ transformationIds).all fun i => (s.audit.filter (·.1 == i)).length == 1)
    "F-TNC-OPERATOR-BY-VOCABULARY" "audit" "every one of the sixteen V1-FC and twelve V2-MT entries is audited once"
  req (s.audit.all fun (_, j) => match j with | .notApplicable r => !r.isEmpty | _ => true)
    "F-TNC-OPERATOR-BY-VOCABULARY" "audit" "an entry judged not applicable carries its reason"
  req (!s.audit.any (·.2 == .unresolved)) "F-TNC-OPERATOR-BY-VOCABULARY" "audit" "an unresolved entry blocks selection"
  req (partitionOk s) "F-TNC-OPERATOR-BY-VOCABULARY" "preservation"
    "the preservation audit is a disjoint, exhaustive partition of the declared property universe"
  .ok (if s.audit.any (·.2 == .applicable) then .selectedForSandbox else .unsupported)

/-- A selection reaching any terminal has audited every registry entry once, none unresolved, with a disjoint and
exhaustive preservation partition, on the registry audit and not on a score. -/
@[gaimua_req "GM-TRE-058"]
theorem select_sound (s : Selection) (t : Terminal) (h : select s = .ok t) :
    s.basis = "registry-audit" ∧ (∀ i ∈ foundationIds ++ transformationIds, (s.audit.filter (·.1 == i)).length = 1) ∧
      (∀ e ∈ s.audit, e.2 ≠ .unresolved) ∧ partitionOk s = true := by
  unfold select at h
  obtain ⟨_, h⟩ := req_bind_ok h
  obtain ⟨h2, h⟩ := req_bind_ok h
  obtain ⟨h3, h⟩ := req_bind_ok h
  obtain ⟨_, h⟩ := req_bind_ok h
  obtain ⟨h5, h⟩ := req_bind_ok h
  obtain ⟨h6, _⟩ := req_bind_ok h
  refine ⟨by simpa using h2, fun i hi => by simpa using List.all_eq_true.mp h3 i hi, fun e he hu => ?_, h6⟩
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, beq_iff_eq] at h5
  exact h5 e he hu

/-! ## §44.8 Sandbox, dossier, countermodels -/

def protectedNamespaces : List String := ["established-world", "proof", "promotion", "publication"]

@[gaimua_req "GM-TRE-017"]
def sandboxAccess (ns : String) : J Unit :=
  req (!protectedNamespaces.contains ns) "F-TNC-SANDBOX-LEAK" "namespace" s!"the sandbox does not reach {ns}"

@[gaimua_req "GM-TRE-017"]
theorem sandboxAccess_sound (ns : String) (h : sandboxAccess ns = .ok ()) : ns ∉ protectedNamespaces := by
  have := req_ok h
  simpa using this

/-- `SandboxDossier` (§44.10), as received. -/
structure Dossier where
  checks : List (String × String)
  failures : List (String × String)
  isolation : Bool
  serialisedAs : String
  deriving DecidableEq, Repr

@[gaimua_req "GM-TRE-018"]
def checkDossier (d : Dossier) : J Unit := do
  req ((d.checks ++ d.failures).all fun (_, scope) => !scope.isEmpty) "F-TNC-DOSSIER-OVERREAD" "scope"
    "every check and failure retains its exact scope"
  req d.isolation "F-TNC-SANDBOX-LEAK" "namespace_isolation" "the dossier records verified namespace isolation"
  req (d.serialisedAs == "DossierOnly") "F-TNC-DOSSIER-OVERREAD" "serialisable_as"
    s!"a dossier is serialised as a dossier only, never as {d.serialisedAs}"

/-- Discharged obligations support no consistency or conservativity claim. -/
@[gaimua_req "GM-TRE-019"]
def fromObligations (claim : String) : J Unit :=
  req (claim != "consistency" && claim != "conservativity") "F-TNC-OBLIGATIONS-AS-CLAIM" "claim"
    s!"the discharge of obligations does not yield a {claim} claim"

/-- The five sandbox dispositions, kept apart; none is "validated". -/
def dispositions : List String :=
  ["satisfiable-within-bound", "no-model-in-exhausted-finite-class", "no-countermodel-found", "consistency-not-assessed",
   "no-bounded-conservativity-violation-found"]

/-- A countermodel refutes exactly its target at its scope. -/
@[gaimua_req "GM-TRE-059"]
def refutes (target scope claimedTarget claimedScope : String) : J Unit :=
  req (target == claimedTarget && scope == claimedScope) "F-TNC-SHORTCUT" "countermodel"
    "a countermodel refutes only the target and scope it was checked for"

/-- What a dossier is read as: each of the four shortcuts, the absence of a countermodel as proof, and "validated"
are refused; a disposition is reported as itself. -/
@[gaimua_req "GM-TRE-059"]
def readAs (disposition reading : String) : J Unit := do
  req (dispositions.contains disposition) "F-TNC-SHORTCUT" "disposition" s!"{disposition} is not a sandbox disposition"
  req (reading == disposition) "F-TNC-SHORTCUT" "reading" s!"{disposition} is not {reading}"

@[gaimua_req "GM-TRE-059"]
theorem readAs_sound (d r : String) (h : readAs d r = .ok ()) : d ∈ dispositions ∧ r = d := by
  unfold readAs at h
  obtain ⟨h1, h2⟩ := req_bind_ok h
  exact ⟨List.contains_iff_mem.mp h1, by simpa using req_ok h2⟩

/-! ## §44.9 Adjudication -/

/-- TNCA submits; the admission is decided by an authority outside GMUS. -/
@[gaimua_req "GM-TRE-020"]
def adjudicate (by_ : String) : J Unit :=
  req (by_ != "TNCA" && independent by_) "F-TNC-SELF-ADJUDICATED" "adjudicated_by" "TNCA submits its candidate; it does not adjudicate"

/-- An exploration admission: what it authorises, and the candidate digest it was taken on. -/
structure Admission where
  candidate : String
  operations : List String
  decision : String
  deriving DecidableEq, Repr

def decisions : List String := ["accepted-for-exploration", "narrowed", "refined", "rejected", "deferred", "quarantined"]

@[gaimua_req "GM-TRE-060"]
def useAdmission (a : Admission) (candidate operation : String) (asStatus : Bool) : J Unit := do
  req (decisions.contains a.decision && !asStatus) "F-TNC-ADMISSION-OVERREAD" "decision"
    "an exploration admission is operational; none of its decisions is an epistemic status"
  req (a.candidate == candidate) "F-TNC-ADMISSION-OVERREAD" "candidate"
    "an admission is not inherited by a changed candidate; a change needs a successor decision"
  req (a.decision == "accepted-for-exploration" && a.operations.contains operation) "F-TNC-ADMISSION-OVERREAD"
    "operations" s!"the admission does not authorise {operation}"

@[gaimua_req "GM-TRE-060"]
theorem useAdmission_sound (a : Admission) (c o : String) (s : Bool) (h : useAdmission a c o s = .ok ()) :
    s = false ∧ a.candidate = c ∧ o ∈ a.operations := by
  unfold useAdmission at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨h2, h⟩ := req_bind_ok h
  have h3 := req_ok h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq, List.contains_iff_mem] at h1 h3
  exact ⟨h1.2, by simpa using h2, h3.2⟩

end GaiMua.Universe.Authoring
