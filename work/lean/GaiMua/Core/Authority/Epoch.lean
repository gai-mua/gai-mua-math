module

public import GaiMua.Core.Artifact.Identity

/-!
# Signed epochs and succession (Chapter 6), and the records of Chapter 7

**Within an epoch nothing of a root changes** (`[GM-KER-014]`): `mutateRoot` refuses every in-place change of a
root's identity, policy, approved axioms, trust anchors, authorisation rules or rollback image, whatever path the
request comes from. **A root is replaced only in a successor epoch**, and `activateEpoch` grants the activation
only on the five items of `[GM-KER-015]` and a rollback-readiness receipt recording the predecessor as restorable
(`[GM-PRM-009]`, `[GM-PRM-033]`), after a proposal, a plan and an activation request recorded separately, the
activation naming an executed plan (`[GM-PRM-032]`). The theorem `activation_ok` states exactly that.
**A result keeps its epoch** (`[GM-PRM-010]`): under a successor it is established only if migration evidence
covers it, and otherwise open. A candidate epoch is its own kind with a proposed binding digest (`[GM-KER-043]`);
a binding validation failure records both bindings with the validator (`[GM-ART-067]`); binding failures are
reported under the shared family `F-BIND-*`, a component's spelling kept as an alias only (`[GM-ART-011]`,
`[GM-ART-073]`).

Chapter 7: requests and reward evidence of a candidate generator are non-authoritative by type (`[GM-KER-045]`);
an evaluation report names evaluator, version and binding, and a component name is no independence
(`[GM-KER-046]`); a passport resolves in one content-addressed hop (`[GM-KER-048]`).
-/

@[expose] public section

namespace GaiMua.Epoch

open Check Identity

/-! ## Immutability within an epoch -/

def rootAspects : List String :=
  ["executable_identity", "policy", "approved_axioms", "trust_anchors", "authorisation_rules", "rollback_image"]

/-- An in-place change of a root within its epoch is refused, whatever the path (workflow, evolution contract,
administration). -/
@[gaimua_req "GM-KER-014" "GM-KER-011"]
def mutateRoot (aspect path : String) : J Unit :=
  refuse "F-ROT-MUTATION-IN-EPOCH" aspect s!"a root's {aspect} does not change within its epoch (path: {path})"

@[gaimua_req "GM-KER-014"]
theorem no_mutation_in_epoch (a p : String) : (mutateRoot a p).isOk = false := rfl

/-! ## Succession -/

def successorItems : List String :=
  ["review_ref", "human_authorisation_ref", "migration_evidence_ref", "replay_ref", "predecessor_image_ref"]

def hasItem (successor : Json) (f : String) : Bool := ((successor.getStr? f).map (!·.isEmpty)).getD false

def succession1 (successor : Json) : J Unit :=
  match successorItems.find? (fun f => !hasItem successor f) with
  | some f => refuse "F-ROT-SUCCESSION-INCOMPLETE" f s!"a successor epoch requires its {f}"
  | none => .ok ()

def succession2 (steps : List String) : J Unit :=
  if steps.take 3 == ["proposal", "migration_plan", "activation_request"] then .ok ()
  else refuse "F-ROT-SUCCESSION-INCOMPLETE" "steps"
    "proposal, migration plan and activation request are recorded separately, in order"

def succession3 (successor : Json) (executedPlans : List String) : J Unit :=
  if executedPlans.contains ((successor.getStr? "migration_plan_ref").getD "") then .ok ()
  else refuse "F-ROT-SUCCESSION-INCOMPLETE" "migration_plan_ref" "the activation names a migration plan that was not executed"

def succession4 (readiness : Json) : J Unit :=
  match readiness with
  | .obj _ =>
    match readiness.get? "predecessor_restorable" with
    | some (.bool true) => .ok ()
    | _ => refuse "F-ROT-PREDECESSOR-UNRECOVERABLE" "predecessor_restorable" "the predecessor image cannot be restored"
  | _ => refuse "F-ROT-SUCCESSION-INCOMPLETE" "rollback_readiness" "a rollback readiness receipt precedes activation"

/-- The activation of a successor epoch (§6.5, §6.7, §6.8). `steps` is the recorded sequence of upgrade acts. -/
@[gaimua_req "GM-KER-015" "GM-PRM-009" "GM-PRM-032" "GM-PRM-033"]
def activateEpoch (successor readiness : Json) (steps : List String) (executedPlans : List String) : J Unit := do
  succession1 successor
  succession2 steps
  succession3 successor executedPlans
  succession4 readiness

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {v : β} (h : (x >>= f) = .ok v) :
    ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- A granted activation had all five succession items, the separate upgrade steps, an executed plan and a
restorable predecessor. -/
@[gaimua_req "GM-KER-015" "GM-PRM-009" "GM-PRM-032" "GM-PRM-033"]
theorem activation_ok (s r : Json) (st ep : List String) (h : activateEpoch s r st ep = .ok ()) :
    (∀ f ∈ successorItems, hasItem s f = true) ∧ st.take 3 = ["proposal", "migration_plan", "activation_request"] ∧
      ep.contains ((s.getStr? "migration_plan_ref").getD "") = true ∧
      r.get? "predecessor_restorable" = some (.bool true) := by
  unfold activateEpoch at h
  obtain ⟨u1, h1, h⟩ := bind_ok h
  obtain ⟨u2, h2, h⟩ := bind_ok h
  obtain ⟨u3, h3, h4⟩ := bind_ok h
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold succession1 at h1
    split at h1
    · cases h1
    · rename_i hn
      intro f hf
      have := List.find?_eq_none.mp hn f hf
      simpa using this
  · unfold succession2 at h2
    split at h2
    · rename_i hc; simpa using hc
    · cases h2
  · unfold succession3 at h3
    split at h3
    · assumption
    · cases h3
  · unfold succession4 at h4
    split at h4
    · split at h4
      · assumption
      · cases h4
    · cases h4

/-- The status under the current epoch of a result established under `established`: it keeps that binding, and is
established under a successor only when migration evidence covers it (`[GM-PRM-010]`). -/
@[gaimua_req "GM-PRM-010"]
def statusUnderEpoch (established current : String) (covered : List String) (result : String) : String :=
  if established == current then "established" else if covered.contains result then "established" else "open"

@[gaimua_req "GM-PRM-010"]
theorem uncovered_open (e c r : String) (cov : List String) (he : e ≠ c) (hr : r ∉ cov) :
    statusUnderEpoch e c cov r = "open" := by
  unfold statusUnderEpoch
  simp [he, hr]

/-- A candidate epoch is a kind of its own, with a proposed binding digest (`[GM-KER-043]`). -/
@[gaimua_req "GM-KER-043"]
def judgeEpochArtifact (a : Json) : J Unit :=
  match a.getStr? "kind" with
  | some "RootEpochCandidateArtifact" =>
    if ((a.getStr? "proposed_binding_digest").map isDigest).getD false then .ok ()
    else refuse "F-ROT-SUCCESSION-INCOMPLETE" "proposed_binding_digest" "a candidate epoch carries a proposed binding digest"
  | some "RootEpochArtifact" =>
    if (a.get? "proposed_binding_digest").isSome then
      refuse "F-ROT-SUCCESSION-INCOMPLETE" "kind" "an active epoch does not carry a proposed digest; a candidate is another kind"
    else .ok ()
  | _ => refuse "F-ROT-SUCCESSION-INCOMPLETE" "kind" "an epoch artifact is RootEpochArtifact or RootEpochCandidateArtifact"

/-- A binding validation failure records both bindings, the validator and its environment (`[GM-ART-067]`). -/
@[gaimua_req "GM-ART-067"]
def judgeBindingFailure (f : Json) : J Unit := do
  for k in ["accepted_binding", "submitted_binding"] do
    match f.get? k with
    | some (.obj _) => pure ()
    | _ => refuse "F-BIND-OMITTED" k s!"a binding validation failure records the {k}"
  for k in ["validator_identity", "validator_environment", "code"] do
    if ((f.getStr? k).map String.isEmpty).getD true then
      refuse "F-BIND-OMITTED" k s!"a binding validation failure records the {k}"

/-- The shared binding failure family (`CANON-018`). -/
def bindingFamily : List String :=
  ["F-BIND-ROLE-ALIAS", "F-BIND-ID-AS-VALUE", "F-BIND-OMITTED", "F-BIND-DUPLICATE", "F-BIND-SUBSTITUTED",
   "F-BIND-DOMAIN-WRONG", "F-BIND-LEGACY-FORM", "F-BIND-EPOCH-UNREGISTERED", "F-BIND-VALUE-UNRESOLVABLE",
   "F-BIND-DIGEST-STORED-ONLY", "F-BIND-CHAPTER-LOCAL", "F-BIND-ALIAS-AS-CODE"]

/-- A component's report of a binding failure: the canonical identifier, with the component's own spelling kept
only as an alias (`[GM-ART-011]`, `[GM-ART-073]`). -/
@[gaimua_req "GM-ART-011" "GM-ART-073"]
def reportBindingFailure (code alias : String) : J Json :=
  if bindingFamily.contains code then .ok (.obj [("code", .str code), ("alias", .str alias)])
  else if code.startsWith "F-BIND-" then
    refuse "F-ABS-LOCAL-BINDING-CODE" "code" s!"{code} is a component-local binding failure; use the shared family"
  else refuse "F-BIND-ALIAS-AS-CODE" "code" s!"a binding failure is reported under its canonical F-BIND identifier"

/-! ## Chapter 7 records -/

/-- Requests and reward evidence of a candidate generator carry non-authoritative standing in their type, and no
decision is derived from them (`[GM-KER-045]`). -/
@[gaimua_req "GM-KER-045"]
def deriveDecision (artifactType : String) : J Unit :=
  if artifactType.startsWith "NonAuthoritative" then
    refuse "F-SLF-AGGREGATE-AUTHORITY" "artifact_type" s!"a {artifactType} carries no authority; no decision derives from it"
  else .ok ()

@[gaimua_req "GM-KER-045"]
def judgeGeneratorOutput (artifactType : String) : J Unit :=
  if artifactType == "NonAuthoritativeActionRequest" || artifactType == "NonAuthoritativeRewardEvidence" then .ok ()
  else refuse "F-SLF-AGGREGATE-AUTHORITY" "artifact_type"
    "a request or reward evidence of a candidate generator is typed non-authoritative"

/-- An evaluation report names evaluator, version and binding; independence by component name alone is refused
(`[GM-KER-046]`). -/
@[gaimua_req "GM-KER-046"]
def judgeEvaluationReport (r : Json) (independenceBasis : String) : J Unit := do
  check Shapes.evaluationReport r
  if independenceBasis == "component-name" then
    refuse "F-SLF-INDEPENDENCE-BY-PROCESS" "independence" "independence is not established by a component name"

/-- A passport resolves in one content-addressed hop to a complete passport (`[GM-KER-048]`). -/
@[gaimua_req "GM-KER-048"]
def resolvePassport (ref : String) (store : List (String × Json)) : J Json :=
  if !isDigest ref then refuse "F-SLF-FLOW-SHORTCUT" "passport_ref" "a passport reference is a content address"
  else match store.lookup ref with
    | some (.obj kvs) =>
      if (kvs.lookup "passport_ref").isSome then
        refuse "F-SLF-FLOW-SHORTCUT" "passport_ref" "a passport is resolved in one hop, never through a chain"
      else .ok (.obj kvs)
    | _ => refuse "F-SLF-FLOW-SHORTCUT" "passport_ref" "the passport reference does not resolve"

/-- State records and observations (`[GM-KER-044]`). -/
@[gaimua_req "GM-KER-044"]
def judgeState (s : Json) : J Unit := check Shapes.stateRecord s

@[gaimua_req "GM-KER-044"]
def judgeObservation (o : Json) : J Unit := check Shapes.observation o

end GaiMua.Epoch
