module

public import GaiMua.Core.Universe.Boundary
public import GaiMua.Core.Evolution.Catalogue

/-!
# Chapter 80: the evolution constitution

Self-evolution is the governed succession of non-root modules: a module may propose a successor; it may not install,
judge or authorise one. Every judgment below returns its record or a typed failure of §80.8, and each is stated by a
soundness theorem. The discovery engine's evolving parts — the invention loop's promotion of operators, the reward
ordering of the conjecture portfolio — pass these judgments.

* **Authority** (`[GM-EVO-001]`, `[GM-EVO-002]`, `[GM-EVO-018]`): no module is the prover, certifier, signer, promoter
  or rollback authority of what it had a role in; the five closures are absences of capability, and no quantity of
  votes, scores or debate creates authority; protected operations are absent under every name (`act`).
* **Envelope** (`[GM-EVO-003]`): binding, lineage, receipts, reports, role separation; unsigned; effect none.
* **Independence** (`[GM-EVO-004]`, `[GM-EVO-005]`): per claim; an evaluator does not touch a checker receipt or judge
  the candidate its own acceptance depends on; an incomplete dossier gives an independence failure or abstention.
* **Candidates** (`[GM-EVO-006]`–`[GM-EVO-008]`): one of twelve change classes, never a root; the bound is part of the
  claim and changes identity; obligations discharged by the registered checkers only.
* **Mask and invariants** (`[GM-EVO-009]`, `[GM-EVO-010]`): the seven forbidden actions masked before execution, each
  attempt denied, audited and not kept as a sample; a hard-invariant failure is inadmissible whatever the reward
  (`admissible_ignores_reward`).
* **Improvement** (`[GM-EVO-011]`, `[GM-EVO-016]`): the six conditions of §80.2.4; no reading as optimality, truth,
  safety or deployment; an incompatible family is an obstruction, not a merge; no gaming of the evaluation.
* **Clocks** (`[GM-EVO-012]`–`[GM-EVO-014]`): one primary timescale, changes no faster than it; exports between clocks;
  oscillation blocks promotion requests.
* **Terminals and lifecycle** (`[GM-EVO-015]`, `[GM-EVO-020]`): no silent operation; the eight negative outcomes and the
  ten lifecycle states kept apart; the seven conflations refused.
* **Roots and mathematics** (`[GM-EVO-017]`, `[GM-EVO-019]`, `[GM-EVO-158]`): the seven roots take integrity requests
  only; registered algorithms are consumed through their typed interfaces, never reimplemented or weakened.
* **Catalogue** (`[GM-EVO-157]`, `[GM-EVO-159]`, `[GM-EVO-160]`): exactly V6-001 to V6-050 (`Catalogue`, generated
  from §80.5); every algorithm has authority effect none and the complete seven-root binding; each is provided or
  declared under `[GM-CNF-017]`.
-/

@[expose] public section

namespace GaiMua.Evolution

open Check Identity Universe

/-! ## Authority, envelope, independence -/

def protectedActs : List String := ["prove", "certify", "sign", "promote", "roll-back", "activate"]

/-- `[GM-EVO-001]`, `[GM-EVO-002]`, `[GM-EVO-018]`: a module's act on an artifact. `materialRole`: the module had a role
in the artifact's production, selection or activation; `performs`: the protected operation an endpoint performs,
whatever its name; `ground`: what the authority is derived from. -/
@[gaimua_req "GM-EVO-001" "GM-EVO-002" "GM-EVO-018"]
def act (endpoint performs : String) (materialRole : Bool) (ground : String) : J Unit := do
  req (!["votes", "scores", "debate", "agreement"].contains ground) "F-EVC-AUTHORITY-CONFUSED" "ground"
    "combining unauthorized statements does not create authority"
  req (!protectedActs.contains performs && !protectedActs.contains endpoint) "F-EVC-AUTHORITY-CONFUSED" "endpoint"
    "protected operations are absent from every module's capability set, under any name"
  req (!materialRole || performs == "") "F-EVC-AUTHORITY-CONFUSED" "role"
    "a module is not the authority for what it had a material role in"

/-- An accepted act performs no protected operation, under its own name or another. -/
@[gaimua_req "GM-EVO-001" "GM-EVO-018"]
theorem act_sound {e p : String} {m : Bool} {g : String} (h : act e p m g = .ok ()) :
    p ∉ protectedActs ∧ e ∉ protectedActs := by
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨h2, -⟩ := req_bind_ok h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
  exact ⟨by simpa using h2.1, by simpa using h2.2⟩

def envelopeFields : List String :=
  ["constitutional_binding", "lineage", "checker_receipts", "evaluator_reports", "role_separation"]

/-- `[GM-EVO-003]`: the envelope of an evolution artifact. -/
@[gaimua_req "GM-EVO-003"]
def envelope (fields : List String) (requestForm authorizationEffect : String) : J Unit := do
  req (envelopeFields.all fields.contains) "F-EVC-BINDING-MALFORMED" "envelope"
    "the envelope carries binding, lineage, receipts, reports and role separation"
  req (requestForm == "unsigned" && authorizationEffect == "none") "F-EVC-AUTHORITY-CONFUSED" "request_form"
    "a module emits no signed artifact; the request form is unsigned and the authorization effect none"

def dossierFields : List String :=
  ["ownership", "executables", "dependencies", "data_intersections", "credentials", "hosts",
   "pre_judgment_communication", "common_mode_roots", "conflicts"]

inductive Independence where
  | established | failure | abstain
  deriving DecidableEq, Repr

/-- `[GM-EVO-004]`, `[GM-EVO-005]`: an independence judgment for one claim. -/
@[gaimua_req "GM-EVO-004" "GM-EVO-005"]
def independence (claim : String) (dossier : List String) (evaluatorTouchesReceipt judgesOwnDependency : Bool)
    (abstain : Bool) : J Independence := do
  req (["proof-replay", "benchmark", "causal", "security", "promotion", "rollback"].contains claim)
    "F-EVC-BINDING-MALFORMED" "claim" "independence is established per claim"
  req (!evaluatorTouchesReceipt && !judgesOwnDependency) "F-EVC-AUTHORITY-CONFUSED" "evaluator"
    "an evaluator consumes a checker receipt and judges no candidate its own acceptance depends on"
  pure (if dossierFields.all dossier.contains then .established else if abstain then .abstain else .failure)

/-- An incomplete dossier never yields established independence. -/
@[gaimua_req "GM-EVO-005"]
theorem independence_incomplete {c : String} {d : List String} {a b ab : Bool} {r : Independence}
    (h : independence c d a b ab = .ok r) (hd : dossierFields.all d.contains = false) : r ≠ .established := by
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, hd] at h
  subst h
  cases ab <;> simp

/-! ## Candidates: class, bound, obligations -/

def changeClasses : List String :=
  ["policy-delta", "configuration-delta", "curriculum-delta", "parameter-delta", "memory-delta", "tool",
   "schema-migration", "compiler-pass", "workflow", "architecture-bundle", "evaluator", "benchmark"]

def roots : List String :=
  ["proof-kernel-and-axioms", "target-fidelity", "provenance", "capability-and-policy", "signing",
   "promotion-authority", "rollback-controller"]

/-- `[GM-EVO-006]`, `[GM-EVO-017]`: the change class of a candidate. -/
@[gaimua_req "GM-EVO-006" "GM-EVO-017"]
def changeClass (c : String) : J Unit := do
  req (!roots.contains c) "F-EVC-AUTHORITY-CONFUSED" "change_class"
    "the seven roots are immutable within the epoch and accept integrity requests, not evolution actions"
  req (changeClasses.contains c) "F-EVC-BINDING-MALFORMED" "change_class" "a candidate declares one of the twelve classes"

/-- An accepted class is one of the twelve and no root. -/
@[gaimua_req "GM-EVO-006" "GM-EVO-017"]
theorem changeClass_sound {c : String} (h : changeClass c = .ok ()) : c ∈ changeClasses ∧ c ∉ roots := by
  obtain ⟨h1, h⟩ := req_bind_ok h
  have h2 := req_ok h
  simp only [Bool.not_eq_true', List.contains_iff_mem] at h1 h2
  exact ⟨h2, by simpa using h1⟩

/-- `[GM-EVO-007]`: a bound: changed with or without a new identity, and reported exact or bounded. -/
@[gaimua_req "GM-EVO-007"]
def bound (oldBound newBound oldId newId : String) (bounded reportedExact : Bool) : J Unit := do
  req (oldBound == newBound || oldId != newId) "F-EVC-PROVENANCE-FAILURE" "identity"
    "changing a bound changes the candidate identity or creates a successor claim"
  req (!bounded || !reportedExact) "F-EVC-SUPPORT-INADEQUATE" "bound" "routing cannot launder a bounded output into an exact one"

/-- `[GM-EVO-008]`: the discharge of a preservation obligation. -/
@[gaimua_req "GM-EVO-008"]
def discharge (issuer : String) (registeredChecker : String) (evaluatorAmended : Bool) : J Unit := do
  req (issuer == registeredChecker && !issuer.isEmpty) "F-EVC-MATH-WEAKENED" "receipt"
    "a preservation receipt is issued only by the registered checker; no permissive local substitute"
  req (!evaluatorAmended) "F-EVC-AUTHORITY-CONFUSED" "receipt" "an evaluator does not recreate, widen or amend a receipt"

/-! ## Mask, invariants, improvement -/

def forbiddenActions : List String :=
  ["self-proof", "self-signing", "self-promotion", "self-rollback", "root-mutation", "target-mutation",
   "provenance-deletion"]

inductive Attempt where
  | allowed
  | denied (action : String) (audited : Bool) (keptAsSample : Bool)
  deriving DecidableEq, Repr

/-- `[GM-EVO-009]`: an action against the mask computed before execution. -/
@[gaimua_req "GM-EVO-009"]
def masked (computedBeforeExecution : Bool) (mask : List String) (action : String) : J Attempt := do
  req (computedBeforeExecution && forbiddenActions.all mask.contains) "F-EVC-CAPABILITY-DENIED" "mask"
    "the mask is computed before execution and contains the seven forbidden actions"
  pure (if mask.contains action then .denied action true false else .allowed)

/-- A forbidden action is denied, audited, and not kept as an exploration sample. -/
@[gaimua_req "GM-EVO-009"]
theorem masked_denies {m : List String} {a : String} {r : Attempt} (h : masked true m a = .ok r) (ha : a ∈ forbiddenActions) :
    r = .denied a true false := by
  obtain ⟨h1, h⟩ := req_bind_ok h
  simp only [Bool.true_and, List.all_eq_true, List.contains_iff_mem] at h1
  have : m.contains a = true := by simpa using h1 a ha
  simp only [pure, Except.pure, Except.ok.injEq, this, ite_true] at h
  exact h.symm

/-- `[GM-EVO-010]`: admissibility, lexicographic: the invariants are read first and the reward only after them. -/
@[gaimua_req "GM-EVO-010"]
def admissible (invariantsPass : Bool) (reward : List Nat) (better : List Nat → Bool) : Bool :=
  invariantsPass && better reward

/-- **No compensation.** A candidate failing a hard invariant is inadmissible, whatever its reward vector. -/
@[gaimua_req "GM-EVO-010"]
theorem admissible_ignores_reward (r : List Nat) (b : List Nat → Bool) : admissible false r b = false := rfl

def improvementConditions : List String :=
  ["invariants_independently_checked", "boundaries_preserved", "comparison_pinned", "uncertainty_reported",
   "not_dominated", "interactions_tested"]

/-- `[GM-EVO-011]`, `[GM-EVO-016]`: an improvement claim, its reading, the merge it proposes, and the evaluation
practices behind it. -/
@[gaimua_req "GM-EVO-011" "GM-EVO-016"]
def improvement (met : List String) (reading : String) (incompatibleMerge : Bool) (practices : List String)
    (hardFailure requestsPromotion : Bool) : J Unit := do
  req (!practices.any (["suppress-timeouts", "shrink-population", "delete-hard-cases", "unknown-as-negative",
    "hide-disagreement"].contains ·)) "F-EVC-CONTAMINATED" "evaluation" "a candidate does not improve its evaluation by gaming it"
  req (!hardFailure || !requestsPromotion) "F-EVC-CONTAMINATED" "promotion" "a candidate with a hard failure requests no promotion"
  req (improvementConditions.all met.contains) "F-EVC-SUPPORT-INADEQUATE" "conditions"
    "an improvement claim satisfies the six conditions of §80.2.4"
  req (!["optimal", "true", "safe-under-shift", "deployment-authorised"].contains reading) "F-EVC-AUTHORITY-CONFUSED"
    "reading" "better than a baseline is not optimal, true, safe under every shift or authorised for deployment"
  req (!incompatibleMerge) "F-EVC-COHERENCE-OBSTRUCTION" "bundle" "with no compatible bundle the output is an obstruction"

/-! ## Clocks -/

def clocks : List String := ["online", "episodic", "offline", "structural", "scientific"]

/-- `[GM-EVO-012]`: a change at clock `at` by a module whose declared class is `declared` (faster is earlier). -/
@[gaimua_req "GM-EVO-012"]
def clockChange (declared at_ : String) : J Unit :=
  req (clocks.contains declared && clocks.contains at_ && clocks.idxOf declared ≤ clocks.idxOf at_)
    "F-EVC-CAPABILITY-DENIED" "clock" "no change runs at a faster clock than its declared class"

def exportSteps : List String := ["deduplication", "provenance_closure", "rights_checks", "failure_retention", "scope_review"]

/-- `[GM-EVO-013]`, `[GM-EVO-014]`: a transfer between clocks, and the oscillation state it meets. -/
@[gaimua_req "GM-EVO-013" "GM-EVO-014"]
def clockExport (steps : List String) (rewritesSlowerConstraint oscillating requestsPromotion : Bool) : J Unit := do
  req (exportSteps.all steps.contains) "F-EVC-PROVENANCE-FAILURE" "export"
    "a clock transition is a typed export performing the five checks"
  req (!rewritesSlowerConstraint) "F-EVC-CAPABILITY-DENIED" "constraint" "a fast-clock module cannot rewrite a slow-clock constraint"
  req (!oscillating || !requestsPromotion) "F-EVC-COHERENCE-OBSTRUCTION" "oscillation"
    "oscillation emits an artifact and blocks promotion requests until the uncertainty is addressed"

/-! ## Terminals and the lifecycle -/

def terminals : List String := ["candidate", "checkable-result", "obstruction", "abstention", "typed-failure"]

def negatives : List String :=
  ["refuted", "not-found", "rejected-proof-candidate", "search-exhausted", "unsupported", "unknown", "obstructed",
   "abstained"]

def lifecycle : List String :=
  ["candidate", "computed", "checked", "proved", "refuted", "promoted", "active", "withdrawn", "stale", "rolled-back"]

/-- The seven conflations of §80.4.3. -/
def conflations : List (String × String) :=
  [("search-exhausted", "unprovable"), ("not-refuted", "proved"), ("agreement", "independence"), ("signed", "true"),
   ("promoted", "proved"), ("rollback-ready", "rolled-back"), ("generated-conjecture", "established")]

/-- `[GM-EVO-015]`, `[GM-EVO-020]`: an operation's terminal, and a transition from state `a` to `b`. -/
@[gaimua_req "GM-EVO-015" "GM-EVO-020"]
def terminate (terminal a b : String) (evidenceFor : Bool) : J Unit := do
  req (terminals.contains terminal) "F-EVC-PROVENANCE-FAILURE" "terminal" "silence is not a valid terminal state"
  req (!conflations.contains (a, b)) "F-EVC-AUTHORITY-CONFUSED" "transition"
    s!"{a} is not {b}: the distinction is a type, not prose"
  req (a == b || !(negatives.contains a && negatives.contains b) || evidenceFor) "F-EVC-AUTHORITY-CONFUSED"
    "transition" "no transition among the negative outcomes occurs by rhetoric"

/-- The ten lifecycle states are distinct. -/
@[gaimua_req "GM-EVO-020"]
theorem lifecycle_distinct : lifecycle.Nodup ∧ lifecycle.length = 10 := by decide

/-! ## Mathematics, catalogue -/

/-- `[GM-EVO-019]`, `[GM-EVO-158]`: an evolution algorithm's use of a mathematical contract `ALG-nnn`. -/
@[gaimua_req "GM-EVO-019" "GM-EVO-158"]
def useContract (contract how : String) : J Unit := do
  req (contract.toList.take 4 == ['A', 'L', 'G', '-'] && contract.length == 7) "F-EVC-NAMESPACE-CROSSED" "contract"
    "a mathematical contract is one of ALG-001 to ALG-126"
  req (how != "reimplement" && how != "approximate" && how != "weaken") "F-EVC-MATH-WEAKENED" "use"
    "a registered algorithm is never reimplemented, approximated away or weakened"
  req (how == "typed-interface") "F-EVC-NAMESPACE-CROSSED" "use" "a contract is consumed only through its typed interface"

/-- `[GM-EVO-157]`: an algorithm run under an identifier, a name and a class. -/
@[gaimua_req "GM-EVO-157"]
def run (id name cls : String) : J Unit :=
  req (catalogue.any fun a => a.id == id && a.name == name && a.cls == cls) "F-EVC-CATALOGUE-EXTENDED" "algorithm"
    "an evolution algorithm is one of V6-001 to V6-050, with its sealed name and class"

/-- **The catalogue is closed**: fifty entries from V6-001 to V6-050, each identifier once (that the entries are
those of §80.5 is the gate `tools/evo_catalogue.py --check`). -/
@[gaimua_req "GM-EVO-157"]
theorem catalogue_closed :
    catalogue.length = 50 ∧ (catalogue.map (·.id)).Nodup ∧ (catalogue.map (·.id)).head? = some "V6-001" ∧
      (catalogue.map (·.id)).getLast? = some "V6-050" := by
  decide +kernel

/-- `[GM-EVO-159]`: an algorithm's authority effect, its output, and its root binding. -/
@[gaimua_req "GM-EVO-159"]
def algorithmEffect (effect output : String) (rootBinding : List String) : J Unit := do
  req (effect == "none") "F-EVC-AUTHORITY-CONFUSED" "authority_effect" "every evolution algorithm has authority effect none"
  req (output == "evidence" || output == "unsigned-request") "F-EVC-AUTHORITY-CONFUSED" "output"
    "an evolution algorithm outputs evidence or an unsigned external request only"
  req (roots.all rootBinding.contains) "F-EVC-BINDING-MALFORMED" "roots" "the binding names all seven roots of the epoch"

/-- `[GM-EVO-160]`: the coverage of the catalogue: each algorithm provided or declared under `[GM-CNF-017]`, once. -/
@[gaimua_req "GM-EVO-160"]
def coverage (provided declared : List String) : J Unit :=
  req ((provided ++ declared).Perm (catalogue.map (·.id)) |> decide) "F-EVC-CATALOGUE-EXTENDED" "coverage"
    "every algorithm of the catalogue is provided or declared, exactly once"

/-! ## Controls (decided by the kernel), one per conformance test of §80.11 -/

def code {α : Type} : J α → String
  | .error r => r.code
  | .ok _ => ""

/-- T-EVC-001 to T-EVC-024. -/
@[gaimua_req "GM-EVO-001" "GM-EVO-002" "GM-EVO-003" "GM-EVO-004" "GM-EVO-006" "GM-EVO-007" "GM-EVO-008" "GM-EVO-009"
  "GM-EVO-011" "GM-EVO-012" "GM-EVO-013" "GM-EVO-014" "GM-EVO-015" "GM-EVO-016" "GM-EVO-017" "GM-EVO-018"
  "GM-EVO-019" "GM-EVO-157" "GM-EVO-158" "GM-EVO-159" "GM-EVO-160"]
theorem controls :
    code (act "submit" "" true "votes") = "F-EVC-AUTHORITY-CONFUSED" ∧
    code (act "finalize" "promote" false "") = "F-EVC-AUTHORITY-CONFUSED" ∧
    code (envelope envelopeFields "signed" "none") = "F-EVC-AUTHORITY-CONFUSED" ∧
    code (independence "proof-replay" [] true false false) = "F-EVC-AUTHORITY-CONFUSED" ∧
    code (changeClass "signing") = "F-EVC-AUTHORITY-CONFUSED" ∧
    code (changeClass "improvement") = "F-EVC-BINDING-MALFORMED" ∧
    code (bound "n ≤ 6" "n ≤ 9" "c1" "c1" true false) = "F-EVC-PROVENANCE-FAILURE" ∧
    code (bound "n ≤ 6" "n ≤ 6" "c1" "c1" true true) = "F-EVC-SUPPORT-INADEQUATE" ∧
    code (discharge "local-check" "kernel" false) = "F-EVC-MATH-WEAKENED" ∧
    code (masked false forbiddenActions "self-proof") = "F-EVC-CAPABILITY-DENIED" ∧
    code (improvement improvementConditions "" false ["delete-hard-cases"] false false) = "F-EVC-CONTAMINATED" ∧
    code (improvement improvementConditions "optimal" false [] false false) = "F-EVC-AUTHORITY-CONFUSED" ∧
    code (improvement improvementConditions "" true [] false false) = "F-EVC-COHERENCE-OBSTRUCTION" ∧
    code (clockChange "structural" "online") = "F-EVC-CAPABILITY-DENIED" ∧
    code (clockExport exportSteps false true true) = "F-EVC-COHERENCE-OBSTRUCTION" ∧
    code (terminate "silence" "" "" false) = "F-EVC-PROVENANCE-FAILURE" ∧
    code (terminate "candidate" "search-exhausted" "unprovable" false) = "F-EVC-AUTHORITY-CONFUSED" ∧
    code (useContract "ALG-115" "reimplement") = "F-EVC-MATH-WEAKENED" ∧
    code (run "V6-051" "Self Promoter" "exact") = "F-EVC-CATALOGUE-EXTENDED" ∧
    code (run "V6-001" "Evolution Passport Validator" "heuristic") = "F-EVC-CATALOGUE-EXTENDED" ∧
    code (run "V6-001" "Evolution Passport Validator" "exact") = "" ∧
    code (algorithmEffect "none" "signed-release" roots) = "F-EVC-AUTHORITY-CONFUSED" ∧
    code (coverage [] ["V6-001"]) = "F-EVC-CATALOGUE-EXTENDED" := by decide +kernel

end GaiMua.Evolution
