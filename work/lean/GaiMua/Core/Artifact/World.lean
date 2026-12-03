module

public import GaiMua.Core.Artifact.Identity
public import GaiMua.Core.Status.Code

/-!
# Worlds, maps, scope and support (Chapters 1, 22, 23 and 24)

The judgments a world, a map between worlds, a transport along it, and a scope or support claim must pass. The
theorems state what an accepted judgment guarantees: a transport never raises status or equality strength and never
relies on an unknown or forbidden property; an identity crosses only `preserve` or `quotient-with-witness` (with
the witness); a conclusion from a certificate never widens the certificate's scope; an instance proceeds only when
it is supported or near the boundary with its measure recorded.
-/

@[expose] public section

namespace GaiMua.World

open Check Identity

def strList (j : Json) (k : String) : List String := Check.strList j k

def isTrue (j : Json) (k : String) : Bool :=
  match j.get? k with
  | some (.bool true) => true
  | _ => false

/-! ## Tasks (§1.9) -/

/-- Compile a task: the six bindings and the epoch binding, an admitted world, and only permitted operations. -/
@[gaimua_req "GM-KER-001" "GM-KER-006" "GM-WLD-001"]
def compileTask (task : Json) (admittedWorlds : List String) (requestedOps : List String) : J Unit := do
  check Shapes.compiledTask task
  let w := (task.getStr? "world_ref").getD ""
  if !admittedWorlds.contains w then
    refuse "F-KER-TASK-WORLD-UNADMITTED" "world_ref" s!"the world {w} is not admitted at this epoch"
  let ops := strList task "permitted_operations"
  match requestedOps.find? (fun o => !ops.contains o) with
  | some o => refuse "F-KER-OP-NOT-PERMITTED" "permitted_operations" s!"the operation {o} is not permitted"
  | none => pure ()

/-- A task that cannot proceed produces an obstruction artifact and nothing else (`[GM-KER-002]`). -/
@[gaimua_req "GM-KER-002" "GM-ART-001"]
def judgeObstruction (o : Json) : J Unit := check Shapes.obstructionArtifact o

/-! ## Worlds (§22) -/

@[gaimua_req "GM-WLD-004"]
def judgeWorld (w : Json) : J Unit := do
  if (w.get? "locality").isNone then
    refuse "F-WLD-LOCALITY-SILENT" "locality" "give a topology or coverage, or the explicit value \"explicit-none\""
  check Shapes.world w

/-- A world is versioned, not edited: a successor shares the identifier, carries a new version and names the
version it supersedes (`[GM-WLD-005]`). -/
@[gaimua_req "GM-WLD-005"]
def judgeWorldSuccession (old new : Json) : J Unit := do
  if new.getStr? "world_id" == old.getStr? "world_id" && new.getStr? "world_version" == old.getStr? "world_version" &&
      Json.canonical new != Json.canonical old then
    refuse "F-WLD-EDITED" "world_version" "a world changed in place; a change produces a new version"
  if new.getStr? "world_id" == old.getStr? "world_id" && new.getStr? "supersedes" != old.getStr? "world_version" then
    refuse "F-WLD-EDITED" "supersedes" "a successor version names the version it supersedes"

/-- A construction or theorem applies only at the categorical height it was established at (`[GM-WLD-006]`). -/
@[gaimua_req "GM-WLD-006"]
def applyAtHeight (established world : String) : J Unit :=
  if established == world then .ok ()
  else refuse "F-WLD-HEIGHT-TRANSFERRED" "categorical_height" s!"established at {established}, applied at {world}"

@[gaimua_req "GM-WLD-007"]
def judgeCandidateWorld (c : Json) : J Unit := do
  if ((c.getArr? "obstruction_refs").getD []).isEmpty then
    refuse "F-WLD-CANDIDATE-UNMOTIVATED" "obstruction_refs" "a candidate world cites at least one obstruction"
  check Shapes.candidateWorld c

/-- A candidate world is never raised above its ceiling, and is admitted only on its own checks (`[GM-WLD-008]`). -/
@[gaimua_req "GM-WLD-008"]
def promoteCandidate (ceiling target : Status) : J Unit :=
  if target == ceiling || target == .Q then .ok ()
  else refuse "F-WLD-CEILING-EXCEEDED" "epistemic_ceiling" s!"the ceiling is {ceiling.toWire}"

@[gaimua_req "GM-WLD-008"]
def admitCandidate (c : Json) (passed : List String) : J Unit :=
  match (strList c "admission_checks").find? (fun k => !passed.contains k) with
  | some k => refuse "F-WLD-ADMITTED-WITHOUT-CHECKS" "admission_checks" s!"the admission check {k} has not passed"
  | none => .ok ()

/-- Identity transport across the four identity policies (§22.4, `[GM-WLD-009]`). -/
@[gaimua_req "GM-WLD-009"]
def transportIdentity (policy : String) (witness : Bool) : J Unit :=
  if policy == "preserve" then .ok ()
  else if policy == "quotient-with-witness" then
    if witness then .ok () else refuse "F-WLD-IDENTITY-UNDECLARED" "identity_policy" "the quotient witness is required"
  else if policy == "fresh-copy" || policy == "non-identifying-link" then
    refuse "F-WLD-IDENTITY-TRANSPORTED" "identity_policy" s!"no identity crosses a {policy} relation"
  else refuse "F-WLD-IDENTITY-UNDECLARED" "identity_policy" "the identity policy is not declared"

/-- An identity crosses only a preserve relation, or a quotient-with-witness relation with its witness. -/
@[gaimua_req "GM-WLD-009"]
theorem identity_transport_ok (p : String) (w : Bool) (h : transportIdentity p w = .ok ()) :
    p = "preserve" ∨ (p = "quotient-with-witness" ∧ w = true) := by
  unfold transportIdentity at h
  by_cases h1 : (p == "preserve") = true
  · left; simpa using h1
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (p == "quotient-with-witness") = true
    · simp only [h2, ↓reduceIte] at h
      cases w
      · cases h
      · right; exact ⟨by simpa using h2, rfl⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> cases h

/-! ## Maps, preservation and transport (§23) -/

/-- A relation between worlds is a directed named map; an equivalence is a pair of maps with both composites
exhibited (`[GM-WLD-010]`). -/
@[gaimua_req "GM-WLD-010"]
def judgeMap (m : Json) : J Unit := do
  if (m.getStr? "source_world").isNone || (m.getStr? "target_world").isNone then
    refuse "F-MAP-UNDIRECTED" "source_world" "a relation between worlds is directed"
  check Shapes.worldMap m

@[gaimua_req "GM-WLD-010"]
def judgeEquivalence (e : Json) : J Unit :=
  if (e.getStr? "forward_map").isSome && (e.getStr? "backward_map").isSome &&
      (e.get? "composite_forward_backward").isSome && (e.get? "composite_backward_forward").isSome then .ok ()
  else refuse "F-MAP-EQUIVALENCE-PRIMITIVE" "composites" "an equivalence is two maps with both composites exhibited"

/-- Every preserved or lost property has a witness or an open obligation (`[GM-WLD-011]`). -/
@[gaimua_req "GM-WLD-011" "GM-WLD-002"]
def judgeProfile (p : Json) : J Unit := do
  check Shapes.preservationProfile p
  let w := (p.get? "witness_refs").getD .null
  match (strList p "preserved" ++ strList p "lost").find? (fun x => (w.get? x).isNone) with
  | some x => refuse "F-MAP-WITNESS-ABSENT" "witness_refs" s!"the property {x} has neither a witness nor an obligation"
  | none => pure ()

/-- The order of equality strengths, strongest first. -/
def strengths : List String := ["equality", "isomorphism", "equivalence", "comparability"]

def rank (s : String) : Nat := (strengths.idxOf s)

/-- A transport along a map with a profile: no reliance on an unknown or forbidden property, the reversal of a
contravariant map applied, a universe shift recorded, and neither status nor strength raised (`[GM-WLD-012]`–
`[GM-WLD-016]`). -/
@[gaimua_req "GM-WLD-012" "GM-WLD-013" "GM-WLD-014" "GM-WLD-015" "GM-WLD-016"]
def judgeTransport (m profile receipt : Json) (source : Status) (sourceStrength : String) : J Unit := do
  judgeProfile profile
  check Shapes.transportReceipt receipt
  let used := strList receipt "properties_used"
  match used.find? (fun x => (strList profile "unknown").contains x) with
  | some x => refuse "F-MAP-UNKNOWN-RELIED-ON" "properties_used" s!"the transport relies on {x}, whose fate is unknown"
  | none => pure ()
  match (strList receipt "inferences").find? (fun x => (strList profile "forbidden").contains x) with
  | some x => refuse "F-MAP-FORBIDDEN-INFERENCE" "inferences" s!"the inference {x} is forbidden by the profile"
  | none => pure ()
  if m.getStr? "variance" == some "contravariant" &&
      !isTrue ((receipt.get? "variance_applied").getD .null) "reversed" then
    refuse "F-MAP-VARIANCE-UNAPPLIED" "variance_applied" "a contravariant map requires the reversal"
  let us := (m.get? "universe_shift").getD .null
  if isTrue us "shifted" &&
      ((us.getStr? "source_universe").isNone || (us.getStr? "target_universe").isNone || (us.get? "size_effect").isNone) then
    refuse "F-MAP-UNIVERSE-SILENT" "universe_shift" "a universe shift records both universes and the size effect"
  let after ← lift ((Status.ofWire ((receipt.getStr? "status_after").getD "")))
  if !(Status.adm after source) then
    refuse "F-MAP-STRENGTH-RAISED" "status_after" s!"the status {after.toWire} is stronger than the source {source.toWire}"
  let st := (receipt.getStr? "equality_strength").getD ""
  if !strengths.contains st || rank st < rank sourceStrength then
    refuse "F-MAP-STRENGTH-RAISED" "equality_strength" s!"the strength {st} is stronger than the source {sourceStrength}"

@[gaimua_req "GM-WLD-015"]
def judgeBridge (b : Json) : J Unit := check Shapes.bridge b

/-! ## Assumptions, scope and support (§24) -/

/-- A compilable closure: computed transitively and free of conflicts (`[GM-WLD-017]`). -/
@[gaimua_req "GM-WLD-017"]
def judgeClosure (c : Json) : J Unit := do
  check Shapes.assumptionClosure c
  if !isTrue c "closure_complete" then
    refuse "F-ASM-CLOSURE-SHALLOW" "closure_complete" "the closure was assumed, not computed"
  if !((c.getArr? "conflicts").getD []).isEmpty then
    refuse "F-ASM-CLOSURE-CONFLICT" "conflicts" "the closure contains hypotheses that cannot both hold"

/-- A result applies only under a closure containing the one it was obtained under (`[GM-WLD-018]`). -/
@[gaimua_req "GM-WLD-018"]
def applyUnder (resultHyps applicationHyps : List String) : J Unit :=
  match resultHyps.find? (fun h => !applicationHyps.contains h) with
  | some h => refuse "F-ASM-CLOSURE-MISMATCH" "assumption_closure" s!"the application omits the hypothesis {h}"
  | none => .ok ()

/-- A result applies only under a closure containing every hypothesis it was obtained under. -/
@[gaimua_req "GM-WLD-018"]
theorem applyUnder_ok (r a : List String) (h : applyUnder r a = .ok ()) : ∀ x ∈ r, x ∈ a := by
  unfold applyUnder at h
  split at h
  · cases h
  · rename_i hn
    intro x hx
    have := List.find?_eq_none.mp hn x hx
    simpa using this

def scopeRank (k : String) : Nat :=
  if k == "Instance" then 0 else if k == "Family" then 1 else if k == "Fragment" then 2 else 3

/-- A scope record never claims more than its evidence: finite, truncated, approximate or bounded evidence supports
no `Universal` scope (`[GM-WLD-019]`, `[GM-KER-024]`). -/
@[gaimua_req "GM-WLD-019" "GM-KER-024"]
def judgeScope (s : Json) (evidenceKind : String) : J Unit := do
  check Shapes.scopeAndBound s
  if s.getStr? "scope_kind" == some "Universal" && evidenceKind != "uniform-proof" then
    refuse "F-ASM-SCOPE-OVERSTATED" "scope_kind" s!"{evidenceKind} evidence does not support a universal scope"

/-- A conclusion drawn from a certificate never exceeds the scope the certificate covers (`[GM-KER-009]`,
`[GM-PRM-008]`, `[GM-WLD-022]`). -/
@[gaimua_req "GM-KER-009" "GM-PRM-008" "GM-WLD-022"]
def conclude (certified requested : String) (finiteDomain : Bool) : J Unit :=
  if finiteDomain && scopeRank requested > scopeRank certified then
    refuse "F-ASM-FINITE-GENERALISED" "scope_kind" "an exhaustive finite result yields no claim beyond its domain"
  else if scopeRank requested > scopeRank certified then
    refuse "F-PLN-SCOPE-EXCEEDED" "scope_kind" s!"the certificate covers {certified}, the request is {requested}"
  else .ok ()

/-- A conclusion drawn from a certificate never has a wider scope than the certificate covers. -/
@[gaimua_req "GM-KER-009" "GM-PRM-008" "GM-WLD-022"]
theorem conclude_ok (c r : String) (f : Bool) (h : conclude c r f = .ok ()) : scopeRank r ≤ scopeRank c := by
  unfold conclude at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i h1; omega

/-- Support (§24.3): proceed on `supported`, or on `near_boundary` with its measure; refuse the rest. -/
@[gaimua_req "GM-WLD-020" "GM-WLD-021"]
def judgeSupport (s : Json) : J Unit := do
  check Shapes.supportJudgment s
  match s.getStr? "support" with
  | some "supported" => pure ()
  | some "near_boundary" =>
    if (s.get? "measure").isNone then
      refuse "F-ASM-PROXIMITY-UNMEASURED" "measure" "a near-boundary instance records its proximity measure"
  | _ => refuse "F-ASM-OOD-PROCEEDED" "support" "unsupported: the instance is out of distribution or of unknown support"

/-- An instance proceeds only when supported, or near the boundary with its proximity measure recorded. -/
@[gaimua_req "GM-WLD-020"]
theorem support_ok (s : Json) (h : judgeSupport s = .ok ()) :
    s.getStr? "support" = some "supported" ∨ (s.getStr? "support" = some "near_boundary" ∧ (s.get? "measure").isSome) := by
  unfold judgeSupport at h
  obtain ⟨u, _, h⟩ := Identity.bind_ok h
  split at h
  · left; assumption
  · rename_i hs
    right
    refine ⟨hs, ?_⟩
    split at h
    · cases h
    · rename_i hm; exact Option.isSome_iff_ne_none.mpr (by simpa using hm)
  · cases h

end GaiMua.World
