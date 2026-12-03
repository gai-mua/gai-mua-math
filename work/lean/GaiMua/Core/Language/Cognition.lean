module

public import GaiMua.Core.Language.Ceiling

/-!
# Chapter 52: GCA, the Grothendieckian Cognitive Architecture

* **The constitution** (`[GM-GCA-001]`–`[GM-GCA-005]`). Inputs resolve to an exact context before work; an agent marks
  none of its outputs proved, effective, admitted, activated, certified, publishable or ready for rendering; each
  non-success is exactly its declared proposition (`failureProposition`); committed records change only by successors
  naming what is retained, changed, lost, invalidated and newly obligated; an operational state is not a status.
* **The effective contract** (`[GM-GCA-006]`–`[GM-GCA-009]`). Components compose conjunctively — permissions, scopes
  and capabilities by intersection, budgets by minimum — so the composite never grants what one component withholds
  (`compose_within`). The five admission conditions are checked before work and a failure is a diagnostic terminal.
  Context identity is the digest of the semantic core (`contextId`), unchanged by a label, title or serialisation; a
  view's absence is not evidence.
* **Direction, conflicts, status coordinates, reports** (`[GM-GCA-010]`–`[GM-GCA-013]`). An extension does not
  strengthen a predecessor's result; a restriction closes no residue, cleanses no provenance, restores no budget and
  erases no failure; conflicts are recorded or branched; downstream results carry the eight coordinates; negative
  results are stated as their bounded propositions.
* **Covers, overlaps, refinement** (`[GM-GCA-014]`–`[GM-GCA-023]`). Coverage obligations carry predicate, witness,
  uncovered regions and bound; topology vocabulary needs its ambient category, coverage data and obligations; the
  term hypercover needs every declared field; restrictions are typed with a loss profile; readiness is not execution;
  compatibility is at its strength and scope; overlaps declare their construction kind; vacuity comes from the theory;
  no self-validation; a refinement cites its predecessor and discharges nothing without re-execution.
* **Reflection** (`[GM-GCA-033]`, `[GM-GCA-034]`). A step over a frozen envelope, classified by its target delta, is
  admitted in the same lineage only when equivalent, with complete counterevidence, budget left and an independent
  reviewer; terminal results are absorbing (`step_terminal`) and a denial does not change the state (`step_deny`).
* **Universes and planes** (`[GM-GCA-024]`–`[GM-GCA-032]`). Profiles declare their parameters; enlargements carry
  their data; smallness and completeness are qualified; a shift binds both world and profile; records carry their
  plane, and composition preserves it; validators keep their mandates; firewall refusals and quarantines say what
  they block and refute nothing.
-/

@[expose] public section

namespace GaiMua.Language.Cognition

open Check Identity Universe

/-! ## §52.1 The constitution -/

def contextFields : List String := ["context", "world_snapshot", "language_package", "assumptions", "target", "scope"]

@[gaimua_req "GM-GCA-001"]
def resolveInput (bound : List (String × String)) (basis : String) : J Unit := do
  req (contextFields.all fun k => (bound.lookup k).any (!·.isEmpty)) "F-GCA-AMBIENT-MEANING" "context"
    "every input resolves to an exact context, world snapshot, language package, assumptions, target and scope"
  req (basis == "binding") "F-GCA-AMBIENT-MEANING" "basis" s!"a {basis} is not a binding"

def selfMarks : List String :=
  ["proved", "globally-effective", "admitted", "activated", "certified", "publishable", "ready-for-rendering"]

@[gaimua_req "GM-GCA-002"]
def markOwn (mark : String) : J Unit :=
  req (!selfMarks.contains mark) "F-GCA-SELF-PROMOTION" "mark" s!"a cognitive agent does not mark its own output {mark}"

/-- The proposition each kind of non-success supports (§52.1, failure fidelity). -/
def failureProposition : String → Option String
  | "search-exhaustion" => some "the authorised search ended without the witness in its examined region"
  | "timeout" => some "an elapsed-time budget ended"
  | "resource-exhaustion" => some "a named budget component reached its limit"
  | "unsupported" => some "an evidence policy was unmet by the accepted evidence"
  | "unresolved" => some "a declared decision procedure ended indeterminately"
  | "coherence-gap" => some "the lower data are present and a required higher witness is absent"
  | "effectivity-unknown" => some "compatibility has not been connected to a validated realisation"
  | _ => none

@[gaimua_req "GM-GCA-003" "GM-GCA-013"]
def reportFailure (kind reported : String) : J Unit :=
  match failureProposition kind with
  | none => refuse "F-GCA-FAILURE-INFLATED" "kind" s!"{kind} is not a declared non-success"
  | some prop => req (reported == prop) "F-GCA-FAILURE-INFLATED" "report"
      s!"a {kind} supports exactly: {prop}; not falsehood, incompatibility, independence, completeness or proof"

@[gaimua_req "GM-GCA-003" "GM-GCA-013"]
theorem reportFailure_sound (k r : String) (h : reportFailure k r = .ok ()) : failureProposition k = some r := by
  unfold reportFailure at h
  cases hp : failureProposition k with
  | none => rw [hp] at h; simp [refuse] at h
  | some p => rw [hp] at h; have := req_ok h; simp at this; rw [this]

def successorFields : List String := ["retained", "changed", "lost", "invalidated", "newly-obligated"]

@[gaimua_req "GM-GCA-004"]
def changeCommitted (inPlace : Bool) (predecessor : String) (named : List String) : J Unit :=
  req (!inPlace && !predecessor.isEmpty && successorFields.all named.contains) "F-GCA-MUTATED" "successor"
    "a change creates a successor citing its predecessor with the retained, changed, lost, invalidated and newly obligated fields"

def operationalStates : List String := ["planned", "running", "ready", "completed", "blocked", "validated-locally"]

@[gaimua_req "GM-GCA-005"]
def reportState (state asStatus : String) : J Unit :=
  req (!operationalStates.contains state || asStatus == "operational") "F-GCA-STATE-AS-STATUS" "state"
    s!"{state} is an operational state, not an epistemic status"

/-! ## §52.2 The effective contract -/

structure Contract where
  permissions : List String
  scope : List String
  capabilities : List String
  budget : Nat
  deriving DecidableEq, Repr

def inter (a b : List String) : List String := a.filter b.contains

/-- Conjunctive composition. -/
def Contract.compose (c d : Contract) : Contract :=
  ⟨inter c.permissions d.permissions, inter c.scope d.scope, inter c.capabilities d.capabilities, min c.budget d.budget⟩

/-- What the composite grants, each component grants: no component supplies what another withholds. -/
@[gaimua_req "GM-GCA-006"]
theorem compose_within (c d : Contract) :
    (∀ p ∈ (c.compose d).permissions, p ∈ c.permissions ∧ p ∈ d.permissions) ∧
    (∀ s ∈ (c.compose d).scope, s ∈ c.scope ∧ s ∈ d.scope) ∧
    (∀ k ∈ (c.compose d).capabilities, k ∈ c.capabilities ∧ k ∈ d.capabilities) ∧
    (c.compose d).budget ≤ c.budget ∧ (c.compose d).budget ≤ d.budget := by
  refine ⟨fun p hp => ?_, fun s hs => ?_, fun k hk => ?_, Nat.min_le_left _ _, Nat.min_le_right _ _⟩ <;>
  · simp only [Contract.compose, inter, List.mem_filter, List.contains_iff_mem] at *
    assumption

/-- An operation is permitted by the composite only when it is in every component's permissions. -/
@[gaimua_req "GM-GCA-006"]
def permits (cs : List Contract) (op : String) (cost : Nat) : J Unit :=
  match cs with
  | [] => refuse "F-GCA-AUTHORITY-COMPOSED" "contract" "an operation needs an effective contract"
  | c :: rest =>
    let e := rest.foldl Contract.compose c
    req (e.permissions.contains op && e.capabilities.contains op && cost ≤ e.budget) "F-GCA-AUTHORITY-COMPOSED"
      "permission" s!"{op} is withheld by a component of the effective contract"

def admissionConditions : List String :=
  ["integrity-valid", "goal-meaningful", "operations-authorised", "status-within-ceiling", "evaluable-within-bounds"]

@[gaimua_req "GM-GCA-007"]
def admitContract (passed : List String) (response : String) : J String :=
  if admissionConditions.all passed.contains then .ok "admitted"
  else do
    req (response == "diagnostic-terminal") "F-GCA-CONTRACT-REPAIRED" "response"
      s!"admission failed on {admissionConditions.filter (!passed.contains ·)}: a diagnostic terminal, never {response}"
    .ok "diagnostic-terminal"

/-- The semantic core of a context: the fields that can change a correct answer. -/
def coreFields : List String :=
  ["target", "binders", "assumptions", "world_snapshot", "language_release", "scope", "excluded", "dependencies",
   "ceiling", "policies"]

def contextId (ctx : Json) : String :=
  payloadId "context-core" "1" (.obj (coreFields.map fun k => (k, (ctx.get? k).getD .null)))

/-- Two contexts are the same exactly when their semantic cores have one digest; labels and titles are not in it. -/
@[gaimua_req "GM-GCA-008"]
def sameContext (a b : Json) (basis : String) : J Bool := do
  req (basis == "semantic-core") "F-GCA-MUTATED" "basis" s!"a {basis} neither changes nor preserves context identity"
  .ok (contextId a == contextId b)

@[gaimua_req "GM-GCA-009"]
def readAbsence (field : String) (fromView : Bool) (authorisedClosure : Bool) : J String :=
  if !fromView || authorisedClosure then .ok "absent"
  else .ok s!"blocked: {field} is not visible in this view; absence from a view is not evidence"

@[gaimua_req "GM-GCA-009"]
def inferAbsence (fromView authorisedClosure : Bool) : J Unit :=
  req (!fromView || authorisedClosure) "F-GCA-VIEW-AS-CLOSURE" "view"
    "absence from a view is not evidence of absence; request an authorised view or return blocked"

/-! ## §52.3, §52.4 Direction, conflicts, coordinates -/

@[gaimua_req "GM-GCA-010"]
def extendResult (predecessorStatus newStatus : Status) : J Unit :=
  req (decide (newStatus ≤ predecessorStatus)) "F-GCA-EXTENSION-RETROACTIVE" "status"
    "an extension does not strengthen a result formed in its predecessor context"

def restrictionForbidden : List String :=
  ["close-unrestricted-residue", "cleanse-provenance", "restore-spent-resources", "erase-observed-failure"]

@[gaimua_req "GM-GCA-010"]
def restrictEffect (effect : String) : J Unit :=
  req (!restrictionForbidden.contains effect) "F-GCA-RESTRICTION-CLEANSES" "restriction" s!"a restriction does not {effect}"

@[gaimua_req "GM-GCA-011"]
def resolveConflict (conflicting : Bool) (resolution : String) : J Unit :=
  req (!conflicting || resolution == "conflict-record" || resolution == "branches") "F-GCA-CONFLICT-ORDERED" "conflict"
    "conflicting changes are recorded as a conflict or branches; no order is chosen for its answer"

def statusCoordinates : List String :=
  ["mathematical-status", "translation-status", "world-binding", "provenance", "freshness", "scope-coverage",
   "capability", "goal-completion"]

@[gaimua_req "GM-GCA-012"]
def checkCoordinates (coords : List (String × String)) (scalar : Bool) : J Unit :=
  req (!scalar && statusCoordinates.all fun c => (coords.lookup c).any (!·.isEmpty)) "F-GCA-SCALAR-CONFIDENCE" "coordinates"
    "a downstream result carries all eight status coordinates, not one confidence value"

/-! ## §52.5, §52.6 Covers, overlaps, refinement -/

@[gaimua_req "GM-GCA-014"]
def coverage (predicate witness : String) (uncovered : Option (List String)) (bounded : Bool) (claim : String) : J Unit := do
  req (!predicate.isEmpty && !witness.isEmpty && uncovered.isSome) "F-GCA-BOUNDED-AS-TOTAL" "coverage"
    "a coverage obligation carries its predicate, witness, uncovered regions and boundedness"
  req (!bounded || claim != "unrestricted") "F-GCA-BOUNDED-AS-TOTAL" "claim" "a bounded pass is not unrestricted coverage"

@[gaimua_req "GM-GCA-015"]
def topologyTerm (ambientCategory coverageData : String) (obligations : List String) (term : String) : J Unit := do
  req (term != "higher-coherence-from-pairwise") "F-GCA-PAIRWISE-INFLATED" "term"
    "a pairwise preparation is not higher coherence"
  req (term != "complete-compatibility-from-sample") "F-GCA-SAMPLING-INFLATED" "term"
    "sampled comparisons are not complete compatibility"
  req (term == "contextual-family" || (!ambientCategory.isEmpty && !coverageData.isEmpty && !obligations.isEmpty))
    "F-GCA-TOPOLOGY-INFLATED" "term" s!"{term} needs an ambient category, coverage data and topology obligations"

def hypercoverFields : List String :=
  ["ambient-category", "coverage-structure", "augmented-simplicial-object", "face-degeneracy-maps",
   "simplicial-identities", "matching-objects", "matching-maps", "cover-obligations", "truncation-bounds",
   "section-assignments", "coherence-schemas", "execution-contract"]

@[gaimua_req "GM-GCA-016"]
def callHypercover (fields : List String) : J Unit :=
  req (hypercoverFields.all fields.contains) "F-GCA-HYPERCOVER-UNDERTYPED" "hypercover"
    s!"the term hypercover needs every declared field; missing {hypercoverFields.filter (!fields.contains ·)}"

@[gaimua_req "GM-GCA-016"]
theorem callHypercover_sound (fs : List String) (h : callHypercover fs = .ok ()) : ∀ f ∈ hypercoverFields, f ∈ fs := by
  intro f hf
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (req_ok h) f hf)

@[gaimua_req "GM-GCA-017"]
def restriction (spec lossProfile : String) (synthesisedFromMap invertedWithoutMap : Bool) : J Unit := do
  req (!spec.isEmpty && !synthesisedFromMap && !invertedWithoutMap) "F-GCA-RESTRICTION-SYNTHESISED" "restriction"
    "each restriction carries its own typed specification; none is synthesised from a context map or inverted"
  req (!lossProfile.isEmpty) "F-GCA-LOSS-HIDDEN" "loss_profile" "a restriction without a loss profile is quarantined"

@[gaimua_req "GM-GCA-018"]
def readReadiness (reading : String) : J Unit :=
  req (reading == "ready-for-admission") "F-GCA-READINESS-INFLATED" "readiness"
    s!"readiness for admission is not {reading}; no readiness transition changes a mathematical status"

@[gaimua_req "GM-GCA-019"]
def compatibilityConclusion (strength scope claim : String) : J Unit :=
  req (!strength.isEmpty && !scope.isEmpty && claim == "compatible-family") "F-GCA-COMPATIBILITY-INFLATED" "claim"
    s!"compatibility at {strength} within {scope} does not give {claim}"

def overlapKinds : List String := ["intersection", "pullback", "common-refinement", "homotopy-pullback"]

@[gaimua_req "GM-GCA-020"]
def overlap (declared used : String) (comparisonTheorem : String) (typedConstruction : Bool) : J Unit := do
  req (overlapKinds.contains declared) "F-GCA-OVERLAP-MISTYPED" "kind" "an overlap declares its construction kind"
  req (declared == used || !comparisonTheorem.isEmpty) "F-GCA-OVERLAP-MISTYPED" "kind"
    s!"a {declared} is not used as a {used} without a comparison theorem"
  req (used != "pullback" || typedConstruction) "F-GCA-OVERLAP-MISTYPED" "pullback"
    "an overlap is a pullback only with a typed construction"

@[gaimua_req "GM-GCA-021"]
def vacuity (basis : String) : J Unit :=
  req (basis == "ambient-theory") "F-GCA-VACUITY-FROM-EMPTINESS" "vacuity" "vacuity comes from the ambient theory, not from emptiness"

@[gaimua_req "GM-GCA-022"]
def localValidation (worker validator : String) (statusEffect : Bool) : J Unit :=
  req (worker != validator && !validator.isEmpty && !statusEffect) "F-GCA-PRODUCER-VALIDATES" "validator"
    "a local worker does not validate its own payload; the validation reference has no status effect"

@[gaimua_req "GM-GCA-023"]
def refinement (predecessor : String) (inheritedFailures : List String) (cited : List String) (dischargesWith : String) :
    J Unit := do
  req (!predecessor.isEmpty && inheritedFailures.all cited.contains) "F-GCA-MUTATED" "predecessor"
    "a refinement cites its predecessor and its inherited failures"
  req (dischargesWith == "" || dischargesWith.startsWith "re-execution:") "F-GCA-REFINEMENT-DISCHARGES" "discharge"
    "an obstruction is discharged only by re-execution evidence"

/-! ## §52.7 Reflection -/

inductive Delta where
  | equivalent | restrictive | expansive | substitutive | indeterminate | corrupting
  deriving DecidableEq, Repr

def Delta.ofTag? : String → Option Delta
  | "equivalent" => some .equivalent | "restrictive" => some .restrictive | "expansive" => some .expansive
  | "substitutive" => some .substitutive | "indeterminate" => some .indeterminate | "corrupting" => some .corrupting
  | _ => none

/-- The state of a reflection lineage. -/
inductive Lineage where
  | open_ (steps : Nat) (budget : Nat)
  | terminal (reason : String)
  deriving DecidableEq, Repr

structure Proposal where
  delta : Delta
  counterevidenceComplete : Bool
  cost : Nat
  author : String
  reviewer : String
  terminate : Bool
  deriving DecidableEq, Repr

inductive Disposition where
  | admitSameLineage | deny (why : String) | requireSuccessor | terminateLineage | existingTerminal
  deriving DecidableEq, Repr

/-- One reflection step: a terminal lineage returns its terminal; a denial leaves the state. -/
@[gaimua_req "GM-GCA-033" "GM-GCA-034"]
def step (l : Lineage) (p : Proposal) : Disposition × Lineage :=
  match l with
  | .terminal r => (.existingTerminal, .terminal r)
  | .open_ n b =>
    if p.terminate then (.terminateLineage, .terminal "terminated")
    else if p.delta != .equivalent then
      if p.delta == .corrupting then (.deny "the target delta is corrupting", l) else (.requireSuccessor, l)
    else if !p.counterevidenceComplete then (.deny "the counterevidence is incomplete", l)
    else if b < p.cost then (.deny "the refinement budget is exhausted", l)
    else if p.reviewer == p.author || p.reviewer.isEmpty then (.deny "the author does not approve the repair", l)
    else (.admitSameLineage, .open_ (n + 1) (b - p.cost))

/-- A terminal lineage is absorbing. -/
@[gaimua_req "GM-GCA-034"]
theorem step_terminal (r : String) (p : Proposal) : step (.terminal r) p = (.existingTerminal, .terminal r) := rfl

/-- A denial does not mutate the admissible state. -/
@[gaimua_req "GM-GCA-034"]
theorem step_deny (l : Lineage) (p : Proposal) (why : String) (l' : Lineage) (h : step l p = (.deny why, l')) : l' = l := by
  unfold step at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h; rfl
        · cases h
      · split at h
        · cases h; rfl
        · split at h
          · cases h; rfl
          · split at h
            · cases h; rfl
            · cases h

/-- A step admitted in the same lineage had an equivalent delta, complete counterevidence, budget, and a reviewer other
than the author. -/
@[gaimua_req "GM-GCA-033"]
theorem step_admit (n b : Nat) (p : Proposal) (l' : Lineage) (h : step (.open_ n b) p = (.admitSameLineage, l')) :
    p.delta = .equivalent ∧ p.counterevidenceComplete = true ∧ p.cost ≤ b ∧ p.reviewer ≠ p.author := by
  unfold step at h
  simp only at h
  split at h
  · cases h
  · split at h
    · split at h <;> cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i h1 h2 h3 h4 h5
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h2
            simp only [Bool.not_eq_true', Bool.not_eq_false] at h3
            simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h5
            exact ⟨h2, by simpa using h3, by omega, h5.1⟩

/-- Continue in the same lineage: admitted only when the step admits it; a terminal lineage is not reopened, and any
other continuation is laundering. -/
@[gaimua_req "GM-GCA-033" "GM-GCA-034"]
def continueLineage (l : Lineage) (p : Proposal) : J Lineage :=
  match l, step l p with
  | .terminal _, _ => refuse "F-GCA-TERMINAL-REOPENED" "lineage" "a terminal lineage is absorbing; later work begins in a successor"
  | _, (.admitSameLineage, l') => .ok l'
  | _, (.deny why, _) => refuse "F-GCA-REFLECTION-LAUNDERED" "proposal" why
  | _, (.requireSuccessor, _) => refuse "F-GCA-REFLECTION-LAUNDERED" "delta"
      "a non-equivalent delta does not continue the lineage; a successor is required"
  | _, (_, l') => .ok l'

/-! ## §52.8 Universes -/

def profileFields : List String :=
  ["smallness-predicate", "indexing-shapes", "closure-operations", "foundation", "logic", "equality-rules",
   "interpreting-world", "set-theoretic-principles", "cardinal-parameters"]

@[gaimua_req "GM-GCA-024"]
def checkUniverseProfile (declared : List String) (universesBy : String) : J Unit := do
  req (profileFields.all declared.contains) "F-GCA-UNIVERSE-ASSUMED" "profile" "a universe profile declares its parameters"
  req (universesBy == "declared-axiom") "F-GCA-UNIVERSE-ASSUMED" "universes"
    "the existence of universes is a declared dependency, not a background convention"

@[gaimua_req "GM-GCA-025"]
def enlargement (inclusion shapesInclusion : String) (preservedClosure : List String) (inferred : String) : J Unit := do
  req (!inclusion.isEmpty && !shapesInclusion.isEmpty && !preservedClosure.isEmpty) "F-GCA-ENLARGEMENT-INFERRED" "data"
    "an enlargement supplies its inclusion, the inclusion of shapes and the preserved closure"
  req (inferred.isEmpty) "F-GCA-ENLARGEMENT-INFERRED" "inference" s!"an enlargement does not give {inferred}"

def smallnessKinds : List String := ["small", "locally-small", "essentially-small", "small-after-transport"]

@[gaimua_req "GM-GCA-026"]
def smallness (profile kind used : String) : J Unit :=
  req (!profile.isEmpty && smallnessKinds.contains kind && kind == used) "F-GCA-SMALLNESS-UNQUALIFIED" "smallness"
    s!"{kind} is not {used}; a smallness claim names its profile and kind"

@[gaimua_req "GM-GCA-027"]
def completeness (indexingProfile : String) (acrossShift : Bool) (requalified : Bool) : J Unit :=
  req (!indexingProfile.isEmpty && (!acrossShift || requalified)) "F-GCA-SMALLNESS-UNQUALIFIED" "completeness"
    "a completeness claim names its indexing profile and is requalified across a shift"

@[gaimua_req "GM-GCA-028"]
def shift (worldRef profileRef : String) (identifyWorldsByProfile : Bool) : J Unit :=
  req (!worldRef.isEmpty && !profileRef.isEmpty && !identifyWorldsByProfile) "F-GCA-PROFILE-AS-WORLD" "shift"
    "a shift binds the source world and the source profile; equal profiles do not identify worlds"

/-! ## §52.9 Planes and validators -/

def planes : List String := ["research", "theorem-interface", "literal-claim"]

/-- A path of records: each carries its plane; an indispensable edge keeps its plane through composition. -/
@[gaimua_req "GM-GCA-029"]
def composePlanes (edges : List (String × Bool)) (composedPlane : String) : J Unit := do
  req (edges.all (planes.contains ·.1) && planes.contains composedPlane) "F-GCA-PLANE-CROSSED" "plane"
    "every record carries its plane label"
  req (edges.all fun (pl, indispensable) => !indispensable || pl == composedPlane) "F-GCA-PLANE-CROSSED" "composition"
    "composition preserves the plane of every indispensable edge"

@[gaimua_req "GM-GCA-030"]
def validatorAct (validator mandate act_ : String) (confersStatus : Bool) : J Unit :=
  req (mandate == act_ && !confersStatus && !validator.isEmpty) "F-GCA-MANDATE-BORROWED" "validator"
    s!"{validator} has the mandate {mandate}, not {act_}; a treaty validation confers no status"

@[gaimua_req "GM-GCA-031"]
def firewallRefusal (crossing : String) (weakerRelation : Option String) (preserved : Bool) (readAsRefutation : Bool) :
    J Unit :=
  req (!crossing.isEmpty && (weakerRelation.isNone || preserved) && !readAsRefutation) "F-GCA-QUARANTINE-AS-VERDICT" "refusal"
    "a firewall refusal names the crossing, keeps any valid weaker relation and refutes nothing"

@[gaimua_req "GM-GCA-032"]
def quarantine (blocked : List String) (readAsFalse : Bool) : J Unit :=
  req (!blocked.isEmpty && !readAsFalse) "F-GCA-QUARANTINE-AS-VERDICT" "quarantine"
    "a quarantine states the blocked operations and is not evidence that the mathematics is false"

end GaiMua.Language.Cognition
