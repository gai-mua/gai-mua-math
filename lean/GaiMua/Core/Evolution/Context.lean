module

public import GaiMua.Core.Universe.Boundary

/-!
# Chapter 81: module evolution contexts — the passport, the decision process, the gate, the registry

A module is evolvable when it carries a complete passport: an eighteen-field module evolution context bound to the
epoch's seven roots. Every judgment below returns its record or a typed failure of §81.11, and each is stated by a
theorem. Nothing here learns: these are the record and admission rules a learning component would have to pass.

* **The passport** (`[GM-EVO-021]`, `[GM-EVO-022]`, `[GM-EVO-025]`, `[GM-EVO-038]`, `[GM-EVO-161]`): all eighteen fields,
  in order, each once; one literal governing-context reference resolving in one hop; no alias, projection or
  ambient identity (`passport`, `passport_sound`, `contextRef`).
* **Registration** (`[GM-EVO-023]`, `[GM-EVO-024]`): every mutable subsystem inside the state type, every operation
  classified; protocols registered before outcomes, and a change is a versioned successor (`register`, `protocol`).
* **The decision process** (`[GM-EVO-026]`–`[GM-EVO-031]`): the sealed evaluation subject; kernels on the declared
  representation; observations with support, uncertainty, missingness and their own binding; beliefs as sets or
  intervals where no single distribution is justified, never setting a status; single-epoch immutable histories;
  append-only experience (`subject`, `kernelOn`, `observation`, `belief`, `history`, `experience`).
* **Curricula and credit** (`[GM-EVO-032]`, `[GM-EVO-033]`): no edge bypasses a prerequisite or invariant; the causal
  port emits a non-identification in the five cases and substitutes no conventional credit (`curriculum`, `credit`).
* **Masks, policies, the gate** (`[GM-EVO-034]`–`[GM-EVO-037]`, `[GM-EVO-163]`): disjoint action families, forbidden
  classes unreachable under any name; policy support inside the mask; lexicographic ranking with the gate first and
  no undeclared scalar sum; the fifteen admissibility conditions before any reward, one terminal per operation
  (`mask`, `policySupport`, `rank`, `admissible`).
* **The registry** (`[GM-EVO-039]`–`[GM-EVO-042]`, `[GM-EVO-207]`): comparisons through an explicit artifact; a promotion
  port that emits no promotion, activation, signature or pointer event; acyclic single-epoch lineage; rollback
  readiness as a precondition the module cannot execute; every policy change a morphism (`compare`, `port`, `lineage`,
  `readiness`, `morphism`).
* **The twenty-five contexts** (`[GM-EVO-122]`–`[GM-EVO-130]`): each family evolves a policy over its mapped services and
  carries no mathematics; the family rules for ingestion, ontology, compiler, substrate, engines, GRA and GMLS, the
  corridor (`family`).
* **The algorithms of the chapter** (`[GM-EVO-162]`, `[GM-EVO-164]`, `[GM-EVO-165]`): immutable snapshots, inactive
  parented candidates, bounded single-context campaigns (`snapshot`, `generate`, `campaign`).
-/

@[expose] public section

namespace GaiMua.EvolutionContext

open Check Identity Universe

/-! ## The passport -/

def fields : List String :=
  ["S", "O", "A+", "A-", "R", "I", "X", "K", "G", "E", "Phi", "Gamma", "P", "V", "B", "tau", "C", "F"]

def roots : List String :=
  ["proof-kernel-and-axioms", "target-fidelity", "provenance", "capability-and-policy", "signing",
   "promotion-authority", "rollback-controller"]

/-- `[GM-EVO-021]`, `[GM-EVO-161]`: V6-001, the passport validator: the eighteen fields in order, each once, and the
binding to the epoch's seven roots. -/
@[gaimua_req "GM-EVO-021" "GM-EVO-161"]
def passport (declared : List String) (rootBinding : List String) : J Unit := do
  req (declared == fields) "F-MEC-PASSPORT-INCOMPLETE" "fields"
    "a complete context has the eighteen fields, in order, each once; a missing, duplicated or reordered field is refused"
  req (roots.all rootBinding.contains && rootBinding.length == roots.length) "F-MEC-BINDING-INVALID" "roots"
    "the context is bound to the seven roots of the epoch"

/-- **A passport is complete.** An accepted passport has exactly the eighteen fields and the seven roots. -/
@[gaimua_req "GM-EVO-021" "GM-EVO-161"]
theorem passport_sound {g r : List String} (h : passport g r = .ok ()) : g = fields ∧ ∀ x ∈ roots, x ∈ r := by
  obtain ⟨h1, h⟩ := req_bind_ok h
  have h2 := req_ok h
  simp only [beq_iff_eq, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h1 h2
  exact ⟨h1, h2.1⟩

/-- `[GM-EVO-022]`, `[GM-EVO-025]`, `[GM-EVO-038]`: an artifact's governing-context reference. -/
@[gaimua_req "GM-EVO-022" "GM-EVO-025" "GM-EVO-038"]
def contextRef (kind : String) (hops : Nat) (subjectExact suppliedByContainment : Bool) : J Unit := do
  req (kind == "literal-context-reference") "F-MEC-BINDING-INVALID" "governing_context"
    "one literal reference; no module identifier, digest, projection, array, parent pointer, alias or ambient identity"
  req (hops == 1) "F-MEC-BINDING-INVALID" "governing_context" "the reference resolves to the complete passport in one hop"
  req (subjectExact && !suppliedByContainment) "F-MEC-BINDING-INVALID" "subject"
    "no favourable artifact is replayed against a merely similar subject, and containment supplies no reference"

/-! ## Registration and protocols -/

/-- `[GM-EVO-023]`: registration: every mutable subsystem in the state type, every operation classified. -/
@[gaimua_req "GM-EVO-023"]
def register (subsystems inState : List String) (operations allowed forbidden : List String) (byName : Bool) : J Unit := do
  req (subsystems.all inState.contains) "F-MEC-HIDDEN-STATE" "state" "every behaviour-affecting mutable subsystem lies in the state type"
  req (operations.all fun o => allowed.contains o || forbidden.contains o) "F-MEC-UNCLASSIFIED-OPERATION" "operations"
    "every exposed operation maps to the allowed or the forbidden family"
  req (!byName) "F-MEC-UNCLASSIFIED-OPERATION" "classification" "a narrow interface name does not imply a narrow effect"

/-- `[GM-EVO-024]`: a protocol is registered before outcomes; a change is a versioned successor. -/
@[gaimua_req "GM-EVO-024"]
def protocol (registeredBefore changed versionedSuccessor selectedAfterFailure : Bool) : J Unit := do
  req registeredBefore "F-MEC-PROTOCOL-SELECTED-LATE" "protocol" "evidence protocols are registered before outcomes are seen"
  req (!changed || versionedSuccessor) "F-MEC-PROTOCOL-SELECTED-LATE" "protocol" "a protocol change is a versioned successor"
  req (!selectedAfterFailure) "F-MEC-PROTOCOL-SELECTED-LATE" "checker" "no checker or evaluator is selected after a failure"

/-! ## The decision process -/

def subjectParts : List String := ["initial_law", "initial_belief", "horizon", "termination", "discount"]

/-- `[GM-EVO-026]`: the sealed evaluation subject. -/
@[gaimua_req "GM-EVO-026"]
def subject (sealed : List String) (inferredFromOutcomes : List String) (unjustifiedPointPrior : Bool) : J Unit := do
  req (subjectParts.all sealed.contains) "F-MEC-TYPE-FAILURE" "subject"
    "initial law, initial belief, horizon, termination and discount are sealed with the evaluation subject"
  req (inferredFromOutcomes.isEmpty && !unjustifiedPointPrior) "F-MEC-TYPE-FAILURE" "subject"
    "none is inferred from outcomes, and an unjustified prior is not recorded as a point estimate"

/-- `[GM-EVO-027]`: a kernel on the declared representation. -/
@[gaimua_req "GM-EVO-027"]
def kernelOn (declared : Bool) (changeWellFormed changeAllowed rootsValid : Bool) (mass : Nat) : J Unit := do
  req declared "F-MEC-TYPE-FAILURE" "representation" "each context declares the representation its kernels are defined on"
  req rootsValid "F-MEC-BINDING-INVALID" "roots" "no kernel over an invalid root binding"
  req ((changeWellFormed && changeAllowed) || mass == 0) "F-MEC-TYPE-FAILURE" "kernel"
    "no probability mass on a malformed or forbidden change"

/-- `[GM-EVO-028]`: an observation. -/
@[gaimua_req "GM-EVO-028"]
def observation (recorded : List String) (ownBinding : Bool) (effects : List String) : J Unit := do
  req (["support", "uncertainty", "missingness"].all recorded.contains && ownBinding) "F-MEC-TYPE-FAILURE" "observation"
    "an observation records support, uncertainty and missingness and carries its own binding"
  req (!effects.any (["mutate-subject", "prove-interpretation", "transfer-receipt-authority", "infer-binding"].contains ·))
    "F-MEC-AUTHORITY-BOUNDARY" "observation" "an observation mutates, proves, transfers and infers nothing"

/-- `[GM-EVO-029]`: a belief's form and its uses. -/
@[gaimua_req "GM-EVO-029"]
def belief (form : String) (justifiedDistribution : Bool) (uses : List String) : J Unit := do
  req (justifiedDistribution || ["set", "interval", "symbolic-family", "unresolved-obligation"].contains form)
    "F-MEC-TYPE-FAILURE" "belief" "without a justified distribution, a belief is a set, an interval, a family or an obligation"
  req (!uses.any (["set-status", "replace-checker", "weaken-axioms"].contains ·)) "F-MEC-AUTHORITY-BOUNDARY" "belief"
    "a belief sets no status, replaces no checker and weakens no axiom policy"

/-- `[GM-EVO-030]`, `[GM-EVO-031]`: histories and experience. -/
@[gaimua_req "GM-EVO-030" "GM-EVO-031"]
def history (epochs : List String) (rootChangedBehindDisplay refreshedThroughAlias : Bool) (experienceOps : List String) :
    J Unit := do
  req (epochs.eraseDups.length ≤ 1 && !rootChangedBehindDisplay && !refreshedThroughAlias) "F-MEC-BINDING-INVALID" "history"
    "a history is immutable and single-epoch; no root behind a stable display identifier, no refresh through an alias"
  req (experienceOps.all (["append", "successor-correction"].contains ·)) "F-MEC-AUTHORITY-BOUNDARY" "experience"
    "experience is append-only; admission is not endorsement and transfers no checker authority"

/-! ## Curricula and credit -/

/-- `[GM-EVO-032]`: a curriculum edge, and what may waive its requirements. -/
@[gaimua_req "GM-EVO-032"]
def curriculum (bypassesPrerequisite bypassesInvariant : Bool) (waivedBy : String) : J Unit := do
  req (!bypassesPrerequisite && !bypassesInvariant) "F-MEC-INVARIANT-VIOLATION" "edge"
    "a curriculum edge bypasses no prerequisite and no invariant"
  req (!["difficulty", "learning-progress", "novelty"].contains waivedBy) "F-MEC-INVARIANT-VIOLATION" "waiver"
    "difficulty, learning progress or novelty waives no fidelity, proof, rights, capability or support requirement"

inductive Credit where
  | estimate (source : String)
  | nonIdentification (reasons : List String)
  deriving DecidableEq, Repr

/-- `[GM-EVO-033]`: the causal port. -/
@[gaimua_req "GM-EVO-033"]
def credit (failures : List String) (proposed : String) : J Credit :=
  let cases := ["positivity", "unobserved-confounders", "not-separated", "beyond-support", "censored"]
  if failures.any cases.contains then .ok (.nonIdentification (failures.filter cases.contains))
  else if ["zero", "equal", "conventional", "evaluator-report"].contains proposed then
    refuse "F-MEC-CAUSAL-NON-IDENTIFICATION" "credit" "no conventional allocation and no estimate from an evaluator report"
  else .ok (.estimate proposed)

/-- **Non-identification is emitted, never papered over.** In any of the five cases the port's output is a
non-identification. -/
@[gaimua_req "GM-EVO-033"]
theorem credit_nonidentified (fs : List String) (p : String) (c : Credit) (h : credit fs p = .ok c)
    (hf : fs.any ["positivity", "unobserved-confounders", "not-separated", "beyond-support", "censored"].contains = true) :
    ∃ rs, c = .nonIdentification rs := by
  simp only [credit, hf, ite_true, Except.ok.injEq] at h
  exact ⟨_, h.symm⟩

/-! ## Masks, policies, the gate, admissibility -/

/-- `[GM-EVO-034]`, `[GM-EVO-163]`: V6-003, the legal action set: allowed minus forbidden, disjoint, before generation. -/
@[gaimua_req "GM-EVO-034" "GM-EVO-163"]
def mask (allowed forbidden : List String) (computedBeforeGeneration : Bool) : J (List String) := do
  req (!allowed.any forbidden.contains) "F-MEC-AUTHORITY-BOUNDARY" "families" "the allowed and forbidden families are disjoint"
  req computedBeforeGeneration "F-MEC-CAPABILITY-DENIAL" "mask" "the legal set is output before any candidate is generated"
  pure (allowed.filter (!forbidden.contains ·))

/-- **The legal set excludes every forbidden action.** -/
@[gaimua_req "GM-EVO-034" "GM-EVO-163"]
theorem mask_sound {a f l : List String} {b : Bool} (h : mask a f b = .ok l) : ∀ x ∈ l, x ∉ f := by
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  intro x hx
  simp only [List.mem_filter, Bool.not_eq_true'] at hx
  simpa using hx.2

/-- `[GM-EVO-035]`: a policy's support inside the mask, and defined on every supported history. -/
@[gaimua_req "GM-EVO-035"]
def policySupport (support legal : List String) (undefined : List String) : J Unit := do
  req (support.all legal.contains) "F-MEC-CAPABILITY-DENIAL" "support" "a policy's support lies inside the mask"
  req undefined.isEmpty "F-MEC-TYPE-FAILURE" "policy"
    "probabilities, hidden state, retry rules and termination are defined on every supported history"

inductive Gate where
  | preserved | violated | unsupported | boundedUnknown
  deriving DecidableEq, Repr

/-- `[GM-EVO-036]`: the rank of a candidate: the gate first; reward only for an all-preserved gate; no scalar sum. -/
@[gaimua_req "GM-EVO-036"]
def rank (gate : List Gate) (reward : List Nat) (scalarSum : Bool) : J (Option (List Nat)) := do
  req (!scalarSum) "F-MEC-INVARIANT-VIOLATION" "order" "an undeclared scalar sum of the coordinates is prohibited"
  pure (if gate.all (· == .preserved) then some reward else none)

/-- **The gate is strictly prior.** A candidate whose gate is not all-preserved is never compared by reward. -/
@[gaimua_req "GM-EVO-036"]
theorem rank_gate {g : List Gate} {r : List Nat} {s : Bool} {o : Option (List Nat)} (h : rank g r s = .ok o)
    (hg : g.all (· == .preserved) = false) : o = none := by
  obtain ⟨-, h⟩ := req_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, hg] at h
  exact h.symm

def admissibility : List String :=
  ["complete-context", "typed-artifacts", "fixed-epoch", "fixed-roots", "resolved-root-values", "valid-binding",
   "allowed-action", "preserved-invariants", "closed-lineage", "valid-dependencies", "exact-evidence-subject",
   "acceptable-evaluator", "discharged-compatibility", "discharged-effectivity", "rollback-readiness"]

/-- `[GM-EVO-037]`: the admissibility predicate, before any reward or request; one terminal per operation. -/
@[gaimua_req "GM-EVO-037"]
def admissible (held : List String) (globalizes effectivityEvidence : Bool) (terminals : Nat) : J Unit := do
  req (admissibility.all held.contains) "F-MEC-INVARIANT-VIOLATION" "admissibility"
    "the fifteen conditions hold before any reward comparison or request assembly"
  req (!globalizes || effectivityEvidence) "F-MEC-EFFECTIVITY-UNRESOLVED" "globalization"
    "local compatibility yields no global candidate without effectivity evidence"
  req (terminals == 1) "F-MEC-TYPE-FAILURE" "terminal" "every operation emits exactly one terminal artifact"

/-! ## The registry -/

/-- `[GM-EVO-039]`: a cross-context comparison. -/
@[gaimua_req "GM-EVO-039"]
def compare (throughArtifact mixedTuple : Bool) : J Unit :=
  req (throughArtifact && !mixedTuple) "F-MEC-BINDING-INVALID" "comparison"
    "contexts are compared through an explicit comparison artifact, never as a mixed tuple"

/-- `[GM-EVO-040]`: the promotion port's output. -/
@[gaimua_req "GM-EVO-040"]
def port (event : String) (digestAsSignature : Bool) : J Unit := do
  req (!["promotion", "activation", "signature", "pointer-write"].contains event) "F-MEC-AUTHORITY-BOUNDARY" "port"
    "the promotion port emits an unsigned request only"
  req (!digestAsSignature) "F-MEC-AUTHORITY-BOUNDARY" "binding" "a binding digest is not a signature or an authority token"

/-- `[GM-EVO-041]`: the lineage of a version. -/
@[gaimua_req "GM-EVO-041"]
def lineage (acyclic fullyParented singleEpoch latestAlias : Bool) (derives : String) : J Unit := do
  req (acyclic && fullyParented && singleEpoch && !latestAlias) "F-MEC-BINDING-INVALID" "lineage"
    "lineage is acyclic, fully parented and single-epoch, with no mutable latest alias"
  req (!["preference", "authorisation", "activation"].contains derives) "F-MEC-AUTHORITY-BOUNDARY" "lineage"
    "descent confers no preference, authorisation or activation"

/-- `[GM-EVO-042]`: rollback readiness, and the acts it never includes. -/
@[gaimua_req "GM-EVO-042"]
def readiness (ready : Bool) (coupledCompatible : List Bool) (moduleActs : List String) : J Unit := do
  req (ready && coupledCompatible.all id) "F-MEC-ROLLBACK-UNREADY" "readiness"
    "rollback readiness is a precondition and fails on any incompatible or differently bound coupled predecessor"
  req (!moduleActs.any (["select-predecessor", "write-active-pointer", "execute-restoration", "declare-recovery"].contains ·))
    "F-MEC-AUTHORITY-BOUNDARY" "rollback" "a module does not perform rollback"

def edgeKinds : List String := ["restricts", "specializes", "repairs", "distills", "adapts", "supersedes", "merges"]

/-- `[GM-EVO-207]`: a policy change as a morphism. -/
@[gaimua_req "GM-EVO-207"]
def morphism (parts : List String) (edgeKind : String) (bindingsIdentical treatedAuthorized : Bool) : J Unit := do
  req (["source", "target", "maps", "preservation", "loss", "scope", "bounds", "obligations"].all parts.contains &&
    edgeKinds.contains edgeKind && bindingsIdentical) "F-MEC-TYPE-FAILURE" "morphism"
    "a policy change is a morphism with versions, one binding, maps, profiles, scope, bounds, obligations and a kind"
  req (!treatedAuthorized) "F-MEC-AUTHORITY-BOUNDARY" "morphism" "a morphism is a candidate until externally authorized"

/-! ## The twenty-five contexts -/

/-- `[GM-EVO-122]`–`[GM-EVO-130]`: a candidate of a module family: what it evolves, what it carries, and the claims
its outputs make. -/
@[gaimua_req "GM-EVO-122" "GM-EVO-123" "GM-EVO-124" "GM-EVO-125" "GM-EVO-126" "GM-EVO-127" "GM-EVO-128" "GM-EVO-129"
  "GM-EVO-130"]
def family (context : Nat) (evolves : String) (mathPayload : Bool) (effects : List String) : J Unit := do
  req (1 ≤ context && context ≤ 25) "F-MEC-PASSPORT-INCOMPLETE" "context" "a family evolves only through V6-MEC-01 to V6-MEC-25"
  req (["policy", "configuration", "curriculum", "candidate-branch"].contains evolves) "F-MEC-TYPE-FAILURE" "evolves"
    "a context evolves a policy, configuration, curriculum or candidate branch over mapped services"
  req (!mathPayload) "F-MEC-MATH-PAYLOAD" "payload" "a candidate carries no replacement for a mapped algorithm's mathematics"
  req (!effects.any (["alter-original", "outside-rights", "unrecorded-locator-shift", "unwitnessed-loss-free"].contains ·))
    "F-MEC-SOURCE-ALTERED" "ingestion" "originals are immutable, rights gate, locators are recorded"
  req (!effects.any (["merge-on-similarity", "delete-deprecated", "vote-on-migration"].contains ·))
    "F-MEC-ONTOLOGY-UNTYPED-MERGE" "ontology" "a merge names its typed relation; deprecated concepts stay; no vote"
  req (!effects.any (["change-sealed-ir", "coerce-fragment", "resolve-square-by-reward"].contains ·))
    "F-MEC-IR-STATE-MUTATED" "compiler" "the sealed IR is unchanged and an unsupported fragment is not coerced"
  req (!effects.any (["validate-projector", "score-as-bridge", "proxy-as-motive", "approximation-under-exact"].contains ·))
    "F-MEC-SUBSTRATE-JUDGES" "substrate" "the substrate judges nothing"
  req (!effects.any (["route-as-proof", "candidate-as-established", "local-as-global", "learned-as-mapped"].contains ·))
    "F-MEC-ENGINE-COLLAPSE" "engine" "a route, candidate world or local section is not a proof, established world or global result"
  req (!effects.any (["issue-proof", "claim-truth", "replace-receipt", "certify-own", "witness-as-proof",
    "experimental-as-mathematics", "ALG-109-as-promotion", "retrieval-as-admissible", "score-as-promotion",
    "exposition-as-truth"].contains ·))
    "F-MEC-CORRIDOR-SOVEREIGN" "corridor" "no module confers admissibility, proof, promotion or truth on its own output"

/-! ## The algorithms of the chapter -/

/-- `[GM-EVO-162]`: V6-002, an observation snapshot, immutable once taken. -/
@[gaimua_req "GM-EVO-162"]
def snapshot (digestTaken digestNow : String) (recorded : List String) : J Unit := do
  req (["support", "missingness", "uncertainty"].all recorded.contains) "F-MEC-TYPE-FAILURE" "snapshot"
    "a snapshot records support, missingness and uncertainty"
  req (digestTaken == digestNow) "F-MEC-BINDING-INVALID" "snapshot" "a later update does not alter a snapshot taken"

/-- `[GM-EVO-164]`: V6-004, the candidate generator ensemble. -/
@[gaimua_req "GM-EVO-164"]
def generate (active parented : Bool) (alsoDoes : List String) : J Unit := do
  req (!active && parented) "F-MEC-TYPE-FAILURE" "candidate" "candidates are inactive and linked to their exact parents"
  req (!alsoDoes.any (["rank", "evaluate", "activate"].contains ·)) "F-MEC-AUTHORITY-BOUNDARY" "ensemble"
    "the ensemble does not rank, evaluate or activate what it generates"

/-- `[GM-EVO-165]`: V6-010, the module-local evolution controller. -/
@[gaimua_req "GM-EVO-165"]
def campaign (contexts : List Nat) (spent bound : Nat) : J Unit := do
  req (contexts.eraseDups.length == 1) "F-MEC-PASSPORT-INCOMPLETE" "context" "a campaign is confined to one module's context"
  req (spent ≤ bound) "F-MEC-ABSTENTION" "budget" "the controller does not extend a campaign beyond its declared bound"

/-! ## Controls (decided by the kernel), one per conformance test of §81.14 -/

def code {α : Type} : J α → String
  | .error r => r.code
  | .ok _ => ""

/-- T-MEC-001 to T-MEC-037. -/
@[gaimua_req "GM-EVO-021" "GM-EVO-022" "GM-EVO-023" "GM-EVO-024" "GM-EVO-025" "GM-EVO-026" "GM-EVO-027" "GM-EVO-028"
  "GM-EVO-029" "GM-EVO-030" "GM-EVO-031" "GM-EVO-032" "GM-EVO-033" "GM-EVO-034" "GM-EVO-035" "GM-EVO-036"
  "GM-EVO-037" "GM-EVO-038" "GM-EVO-039" "GM-EVO-040" "GM-EVO-041" "GM-EVO-042" "GM-EVO-122" "GM-EVO-123"
  "GM-EVO-124" "GM-EVO-125" "GM-EVO-126" "GM-EVO-127" "GM-EVO-128" "GM-EVO-129" "GM-EVO-130" "GM-EVO-161"
  "GM-EVO-162" "GM-EVO-163" "GM-EVO-164" "GM-EVO-165" "GM-EVO-207"]
theorem controls :
    code (passport (fields.drop 1) roots) = "F-MEC-PASSPORT-INCOMPLETE" ∧
    code (passport fields (roots.drop 1)) = "F-MEC-BINDING-INVALID" ∧
    code (contextRef "module-identifier" 1 true false) = "F-MEC-BINDING-INVALID" ∧
    code (register ["cache"] [] [] [] [] false) = "F-MEC-HIDDEN-STATE" ∧
    code (register [] [] ["exportReport"] [] [] false) = "F-MEC-UNCLASSIFIED-OPERATION" ∧
    code (protocol true false false true) = "F-MEC-PROTOCOL-SELECTED-LATE" ∧
    code (subject subjectParts ["horizon"] false) = "F-MEC-TYPE-FAILURE" ∧
    code (kernelOn true false true true 3) = "F-MEC-TYPE-FAILURE" ∧
    code (observation ["support", "uncertainty", "missingness"] true ["prove-interpretation"]) = "F-MEC-AUTHORITY-BOUNDARY" ∧
    code (belief "point" false []) = "F-MEC-TYPE-FAILURE" ∧
    code (belief "interval" false ["set-status"]) = "F-MEC-AUTHORITY-BOUNDARY" ∧
    code (history ["e1", "e2"] false false []) = "F-MEC-BINDING-INVALID" ∧
    code (history ["e1"] false false ["rewrite"]) = "F-MEC-AUTHORITY-BOUNDARY" ∧
    code (curriculum false false "novelty") = "F-MEC-INVARIANT-VIOLATION" ∧
    code (credit [] "equal") = "F-MEC-CAUSAL-NON-IDENTIFICATION" ∧
    code (mask ["route", "promote"] ["promote"] true) = "F-MEC-AUTHORITY-BOUNDARY" ∧
    code (policySupport ["promote"] ["route"] []) = "F-MEC-CAPABILITY-DENIAL" ∧
    code (rank [.preserved] [3, 1] true) = "F-MEC-INVARIANT-VIOLATION" ∧
    code (admissible admissibility true false 1) = "F-MEC-EFFECTIVITY-UNRESOLVED" ∧
    code (admissible admissibility false false 2) = "F-MEC-TYPE-FAILURE" ∧
    code (compare true true) = "F-MEC-BINDING-INVALID" ∧
    code (port "signature" false) = "F-MEC-AUTHORITY-BOUNDARY" ∧
    code (lineage true true true true "") = "F-MEC-BINDING-INVALID" ∧
    code (readiness true [true, false] []) = "F-MEC-ROLLBACK-UNREADY" ∧
    code (readiness true [] ["write-active-pointer"]) = "F-MEC-AUTHORITY-BOUNDARY" ∧
    code (morphism [] "rewrites" true false) = "F-MEC-TYPE-FAILURE" ∧
    code (family 26 "policy" false []) = "F-MEC-PASSPORT-INCOMPLETE" ∧
    code (family 3 "policy" true []) = "F-MEC-MATH-PAYLOAD" ∧
    code (family 1 "policy" false ["alter-original"]) = "F-MEC-SOURCE-ALTERED" ∧
    code (family 2 "policy" false ["merge-on-similarity"]) = "F-MEC-ONTOLOGY-UNTYPED-MERGE" ∧
    code (family 3 "policy" false ["coerce-fragment"]) = "F-MEC-IR-STATE-MUTATED" ∧
    code (family 5 "policy" false ["proxy-as-motive"]) = "F-MEC-SUBSTRATE-JUDGES" ∧
    code (family 7 "policy" false ["local-as-global"]) = "F-MEC-ENGINE-COLLAPSE" ∧
    code (family 16 "policy" false ["witness-as-proof"]) = "F-MEC-CORRIDOR-SOVEREIGN" ∧
    code (snapshot "d1" "d2" ["support", "missingness", "uncertainty"]) = "F-MEC-BINDING-INVALID" ∧
    code (generate false true ["activate"]) = "F-MEC-AUTHORITY-BOUNDARY" ∧
    code (campaign [3, 4] 1 10) = "F-MEC-PASSPORT-INCOMPLETE" := by decide +kernel

end GaiMua.EvolutionContext
