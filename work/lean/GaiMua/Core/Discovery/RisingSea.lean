module

public import GaiMua.Core.Math.Finite
public import GaiMua.Core.Bytes.Frame

/-!
# Chapter 74: rising-sea events

An event begins with a frozen manifest and ends with an immutable closure (`[GM-RMD-018]`). Between them every
change is a successor artifact (`[GM-RMD-019]`), recorded as a step.

* **Two freezes** (`[GM-RMD-020]`, `[GM-RMD-021]`). The semantic digest is taken over the semantic projection
  only; a projection naming an operational field is refused (`F-RSE-OPERATIONAL-IN-DIGEST`). The record digest
  binds the operational grants as well. A step is admitted only against the digests the freezes fixed.
* **Steps** (`[GM-RMD-022]`, `[GM-RMD-031]`). `advance` checks the chain of state digests, the step kind, the
  authority effect `NONE`, discharge by criteria (never by recategorisation) and the retention inclusion
  `O_open(n) ⊆ O_carried ∪ O_discharged ∪ O_terminal`; the spend only grows (`advance_retains`,
  `advance_spend_monotone`).
* **Shortcuts** (`[GM-RMD-023]`): a deleted predicate, a forgotten invariant, a weakened equality, a renamed
  unknown — each detected against the manifest and failed (`shortcuts_sound`).
* **Progress** (`[GM-RMD-025]`): a partial order on declared components; incomparable components are reported as
  such, never aggregated.
* **Fixed point** (`[GM-RMD-026]`), **closure** (`[GM-RMD-027]`–`[GM-RMD-029]`), **successor edge**
  (`[GM-RMD-030]`).
-/

@[expose] public section

namespace GaiMua.RisingSea

open Finite

def strs (j : Json) (k : String) : List String :=
  ((j.getArr? k).getD []).filterMap fun | .str s => some s | _ => none

/-! ## The two freezes -/

def semanticFields : List String :=
  ["objective_ref", "initial_subjects", "baseline_target_and_hypotheses", "protected_invariants",
   "permitted_change_classes", "forbidden_change_classes", "progress_measure_ref", "fixed_point_obligation_set_ref",
   "authority_map_ref", "stop_conditions", "maximum_generations", "frozen_predicates", "equality_profile",
   "equality_order", "primitive_vocabulary"]

/-- The fields that never enter semantic identity ([S01, Vol. III, §75.4, p. 9495]). -/
def operationalFields : List String :=
  ["budget", "initial_budget", "remaining_budget", "timestamp", "lease", "event_position", "receipt_arrival_time",
   "storage_address", "random_identifier", "freeze_bit", "spent"]

def project (m : Json) (ks : List String) : Json :=
  .obj (ks.filterMap fun k => (m.get? k).map (k, ·))

/-- A digest under the registered manifest domain; the two freezes are separated by their schema identifiers. A
digest that cannot be computed is a value no recorded digest equals, so the check that reads it fails closed. -/
def digestOf (schema : String) (j : Json) : String :=
  match Frame.jcsDigest "GAI-MUA/JCS/MANIFEST/v1" schema j with
  | .ok d => d.hex
  | .error e => "unavailable:" ++ e.code

def semanticDigest (m : Json) : String := digestOf "gaimua.rising-sea.semantic-manifest/v1" (project m semanticFields)
def recordDigest (m : Json) : String :=
  digestOf "gaimua.rising-sea.manifest-record/v1"
    (.obj [("semantic", .str (semanticDigest m)), ("operational", (m.get? "operational_grants").getD .null)])

/-- The first freeze: every semantic field present, and a semantic projection that names no operational field. -/
@[gaimua_req "GM-RMD-018" "GM-RMD-021"]
def freezeSemantic (m : Json) : R String :=
  match semanticFields.find? (fun k => (m.get? k).isNone) with
  | some k => .error ("F-RSE-UNFROZEN-START", s!"the manifest lacks {k}; the event cannot be frozen")
  | none =>
    match (strs m "semantic_identity_projection").find? (operationalFields.contains ·) with
    | some k => .error ("F-RSE-OPERATIONAL-IN-DIGEST", s!"the semantic projection names the operational field {k}")
    | none =>
      let d := semanticDigest m
      if d.startsWith "unavailable:" then .error ("F-RSE-UNFROZEN-START", s!"the semantic digest cannot be computed ({d})")
      else .ok d

@[gaimua_req "GM-RMD-021"]
theorem freezeSemantic_excludes (m : Json) (d : String) (h : freezeSemantic m = .ok d) :
    ∀ k ∈ strs m "semantic_identity_projection", k ∉ operationalFields := by
  intro k hk hop
  unfold freezeSemantic at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hn
      have := List.find?_eq_none.mp hn k hk
      simp_all

/-- A manifest carrying both freezes, unchanged since. -/
@[gaimua_req "GM-RMD-020"]
def checkFrozen (m : Json) : R Unit :=
  match m.getStr? "semantic_manifest_digest", m.getStr? "manifest_record_digest" with
  | some s, some r =>
    if s != semanticDigest m then .error ("F-RSE-MANIFEST-MUTATED", "a semantic field changed after the first freeze")
    else if r != recordDigest m then .error ("F-RSE-MANIFEST-MUTATED", "an operational field changed after the second freeze")
    else .ok ()
  | _, _ => .error ("F-RSE-UNFROZEN-START", "a step runs only after both freezes have committed")

/-! ## Steps -/

def stepKinds : List String :=
  ["probe", "world_successor_proposal", "structure_compilation", "language_use", "language_successor_proposal",
   "treaty_review", "validation", "intervention", "coordination_check"]

/-- The state an event step departs from. -/
structure State where
  digest : String
  openObs : List String
  spent : Nat
  stopped : Bool

structure Step where
  predecessor : String
  kind : String
  opened : List String
  discharged : List (String × String)
  carried : List String
  terminal : List String
  debit : Nat
  authority : String
  successor : String

def notStopped (s : State) : R Unit :=
  need (!s.stopped) "F-RSE-CLOSURE-REOPENED" "a step names a terminal closure as its predecessor"

def chained (s : State) (st : Step) : R Unit :=
  need (st.predecessor == s.digest) "F-RSE-PREDECESSOR-EDITED"
    "the step does not depart from the recorded state: an intra-event change edits rather than succeeds"

def kindOk (st : Step) : R Unit := need (stepKinds.contains st.kind) "F-RSE-PREDECESSOR-EDITED" s!"{st.kind} is not a step kind"

def authorityNone (st : Step) : R Unit :=
  need (st.authority == "NONE") "F-RSE-AUTHORITY-COLLAPSED"
    "a step has authority effect NONE; proposal, validation, proof, activation, status and publication do not collapse"

def byCriteria (st : Step) : R Unit :=
  match st.discharged.find? (fun (_, by_) => by_ != "criteria") with
  | some (o, _) => .error ("F-RSE-OBLIGATION-MOVED", s!"{o} is discharged by recategorisation, not by its criteria")
  | none => .ok ()

def retained (s : State) (st : Step) : R Unit :=
  match s.openObs.find? (fun o => !(st.carried.contains o || (st.discharged.map (·.1)).contains o ||
      st.terminal.contains o)) with
  | some o => .error ("F-RSE-OBLIGATION-LOST", s!"the open obligation {o} is neither carried, discharged nor terminally disposed")
  | none => .ok ()

/-- `[GM-RMD-022]`, `[GM-RMD-031]`: one step, checked and applied. -/
@[gaimua_req "GM-RMD-019" "GM-RMD-022" "GM-RMD-031"]
def advance (s : State) (st : Step) : R State :=
  notStopped s >>= fun _ => chained s st >>= fun _ => kindOk st >>= fun _ => authorityNone st >>= fun _ =>
  byCriteria st >>= fun _ => retained s st >>= fun _ =>
  .ok ⟨st.successor, st.carried ++ st.opened, s.spent + st.debit, false⟩

/-- **Retention (I4).** Every obligation open before an admitted step is carried, discharged by its criteria, or
terminally disposed after it. -/
@[gaimua_req "GM-RMD-022"]
theorem advance_retains (s : State) (st : Step) (s' : State) (h : advance s st = .ok s') :
    ∀ o ∈ s.openObs, o ∈ st.carried ∨ o ∈ st.discharged.map (·.1) ∨ o ∈ st.terminal := by
  intro o ho
  unfold advance at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, hr, -⟩ := bind_ok h
  unfold retained at hr
  split at hr
  · cases hr
  · rename_i hn
    have := List.find?_eq_none.mp hn o ho
    cases h1 : st.carried.contains o <;> cases h2 : (st.discharged.map (·.1)).contains o <;>
      cases h3 : st.terminal.contains o <;> simp_all

/-- **Spend (I3).** The cumulative spend never decreases along an admitted step. -/
@[gaimua_req "GM-RMD-021" "GM-RMD-031"]
theorem advance_spend_monotone (s : State) (st : Step) (s' : State) (h : advance s st = .ok s') :
    s.spent ≤ s'.spent := by
  unfold advance at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  exact Nat.le_add_right _ _

/-! ## The four shortcuts -/

/-- What a successor world offers against the frozen manifest. -/
structure Successor where
  expressible : List String
  invariants : List (String × Nat)
  equality : String
  primitives : List (String × String × String)

/-- `[GM-RMD-023]`: the four prohibited shortcuts, each failed with its identifier. `floors` are the protected
invariants with their floors; `order` lists the equality profiles from the finest to the coarsest. -/
@[gaimua_req "GM-RMD-023"]
def checkShortcuts (frozen : List String) (floors : List (String × Nat)) (order : List String) (eq0 : String)
    (s : Successor) : R Unit :=
  match frozen.find? (fun p => !s.expressible.contains p) with
  | some p => .error ("F-RSE-PREDICATE-DELETED", s!"the frozen predicate {p} is not expressible in the successor")
  | none =>
  match floors.find? (fun (i, f) => ((s.invariants.lookup i).map (fun v => decide (v < f))).getD true) with
  | some (i, _) => .error ("F-RSE-INVARIANT-FORGOTTEN", s!"the protected invariant {i} fell below its floor or left the profile")
  | none =>
  if ((order.idxOf? s.equality).getD order.length) > ((order.idxOf? eq0).getD 0) then
    .error ("F-RSE-EQUALITY-WEAKENED", s!"the successor's equality profile {s.equality} is coarser than {eq0}")
  else
  match s.primitives.find? (fun (_, anchor, replaced) => anchor.isEmpty || anchor == replaced) with
  | some (n, _, _) => .error ("F-RSE-UNKNOWN-RENAMED", s!"the primitive {n} has no semantic anchor beyond the unknown it replaced")
  | none => .ok ()

/-- A successor that passes keeps every frozen predicate expressible and every protected invariant at its floor. -/
@[gaimua_req "GM-RMD-023"]
theorem shortcuts_sound (fr : List String) (fl : List (String × Nat)) (ord : List String) (e : String)
    (s : Successor) (h : checkShortcuts fr fl ord e s = .ok ()) :
    (∀ p ∈ fr, p ∈ s.expressible) ∧ (∀ x ∈ fl, ∃ v, s.invariants.lookup x.1 = some v ∧ x.2 ≤ v) := by
  unfold checkShortcuts at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      refine ⟨fun p hp => by simpa using List.find?_eq_none.mp h1 p hp, fun ⟨i, f⟩ hx => ?_⟩
      have := List.find?_eq_none.mp h2 (i, f) hx
      cases hl : s.invariants.lookup i with
      | none => simp [hl] at this
      | some v =>
        simp [hl] at this
        exact ⟨v, rfl, by omega⟩

/-! ## Progress, fixed point, closure, successor -/

inductive Progress where
  | equivalent | strict | regression | incomparable
  deriving DecidableEq, Repr

def Progress.name : Progress → String
  | .equivalent => "Equivalence" | .strict => "StrictProgress" | .regression => "Regression"
  | .incomparable => "Incomparability"

/-- Components that are not progress unless the manifest's objective relation says so ([S01, Vol. III, §75.16]). -/
def notProgress : List String :=
  ["symbol_count", "world_size", "generation_index", "model_confidence", "agreement", "sample_success"]

/-- `[GM-RMD-025]`: the declared partial order on components `(name, before, after)`, larger is better. -/
@[gaimua_req "GM-RMD-025"]
def assessProgress (declared : List String) (cs : List (String × Rat × Rat)) (aggregate : Bool) : R Progress :=
  if aggregate then .error ("F-RSE-SCORE-AGGREGATED", "incomparable components are not averaged into a score")
  else match cs.find? (fun (n, _, _) => notProgress.contains n && !declared.contains n) with
  | some (n, _, _) => .error ("F-RSE-SCORE-AGGREGATED", s!"{n} is not progress unless the objective relation says so")
  | none =>
    let up := cs.any fun (_, a, b) => a < b
    let down := cs.any fun (_, a, b) => b < a
    .ok (if up && down then .incomparable else if up then .strict else if down then .regression else .equivalent)

/-- The six conditions of the bounded fixed point (§74.2.2). -/
def fixedPointConditions : List String :=
  ["no_language_successor", "no_world_pressure", "treaties_fresh", "blocking_obligations_discharged",
   "semantic_digest_stable", "ledgers_monotone"]

@[gaimua_req "GM-RMD-026"]
def checkFixedPoint (met : List String) (rechecks : Nat) (sharedAssumption : Bool) (exiled : List String) : R Unit :=
  match fixedPointConditions.find? (fun c => !met.contains c) with
  | some c => .error ("F-RSE-FALSE-FIXED-POINT", s!"the condition {c} is not met")
  | none =>
    if rechecks < 2 then .error ("F-RSE-FALSE-FIXED-POINT", "inactivity: the required recheck receipts are absent")
    else if sharedAssumption then .error ("F-RSE-FALSE-FIXED-POINT", "agreement resting on a shared unchecked assumption")
    else if !exiled.isEmpty then .error ("F-RSE-FIXED-POINT-BY-EXILE", s!"material pressure moved to a successor: {exiled}")
    else .ok ()

/-- Every ground the facts of the event make applicable. -/
def applicableGrounds (objective fixedPoint residuals drift exhausted failed : Bool) : List String :=
  (if objective then ["OBJECTIVE_DISCHARGED"] else []) ++ (if fixedPoint then ["BOUNDED_FIXED_POINT"] else []) ++
  (if residuals then ["RESIDUAL_ACCEPTED"] else []) ++ (if drift then ["SEMANTIC_DRIFT"] else []) ++
  (if exhausted then ["BUDGET_EXHAUSTED"] else []) ++ (if failed then ["FAILED"] else [])

/-- `[GM-RMD-027]`–`[GM-RMD-029]`: the closure carries every applicable ground and a benchmarked verdict. -/
@[gaimua_req "GM-RMD-027" "GM-RMD-028" "GM-RMD-029"]
def checkClosure (required listed : List String) (verdict : Json) (activates : Bool) : R Unit :=
  match required.find? (fun g => !listed.contains g) with
  | some g => .error ("F-RSE-GROUND-SUPPRESSED", s!"the applicable ground {g} is omitted")
  | none =>
    if activates then .error ("F-RSE-CLOSURE-ACTIVATES", "closure does not activate the final world or language")
    else match verdict with
      | .str "NoMeasurableGain" => .ok ()
      | _ => if ["benchmark", "scope", "evidence"].all (fun k => (verdict.get? k).isSome) then .ok ()
        else .error ("F-RSE-GAIN-UNBENCHMARKED", "the difficulty verdict names its benchmark, scope and evidence")

@[gaimua_req "GM-RMD-027"]
theorem closure_grounds (req lst : List String) (v : Json) (a : Bool) (h : checkClosure req lst v a = .ok ()) :
    ∀ g ∈ req, g ∈ lst := by
  intro g hg
  unfold checkClosure at h
  split at h
  · cases h
  · rename_i hn; simpa using List.find?_eq_none.mp hn g hg

/-- `[GM-RMD-030]`: the import map of a successor edge is total on the material items and inherits the spend. -/
@[gaimua_req "GM-RMD-030"]
def checkImport (material : List String) (imports : List (String × String)) (spentBefore inherited : Nat) : R Unit :=
  let dispositions := ["applicable", "stale", "superseded", "narrowed", "quarantined", "provenance"]
  match material.find? (fun i => !((imports.lookup i).map (dispositions.contains ·)).getD false) with
  | some i => .error ("F-RSE-SILENT-INHERITANCE", s!"the material item {i} has no disposition: silence is not inheritance")
  | none =>
    if inherited < spentBefore then .error ("F-RSE-BUDGET-RESET", "the successor does not inherit the attributable expenditure")
    else .ok ()

end GaiMua.RisingSea
