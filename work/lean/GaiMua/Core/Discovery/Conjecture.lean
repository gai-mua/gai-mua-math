module

public import GaiMua.Core.Universe.Boundary

/-!
# Chapter 75: obstruction-driven conjecture generation, its falsifiers and its status ceiling

Every judgment returns its record or a typed failure of §75.7, and each accepted judgment is stated by a soundness
theorem. The discovery engine's conjecture pipeline (`gaimua.discover.conjecture`) passes these judgments
(`judge cjg_*`, `GaiMua.JudgeCjg`).

* **The input** (`[GM-RMD-033]`, `[GM-RMD-034]`): an obstruction names the unchanged target, the failed operation,
  the objects, the environment and a replayable witness, carries a registered kind and a witness-semantics record
  with its logical force, and is read only against the locked target digest (`validateObstruction`).
* **No inference from failure** (`[GM-RMD-032]`): a negation, a necessity, a naturalness or a novelty is never
  inferred from the failure that produced a candidate (`inferFromFailure`).
* **The candidate** (`[GM-RMD-035]`–`[GM-RMD-038]`): grammatically derived and never reported as supported by its
  seed; an obstruction-completeness candidate states both implications, each with its falsifiers; produced by a
  registered transformation, never by a forbidden one; within the authorised scope; formal or carrying a
  formalization obligation, and never dispatched to a proof searcher unformalized (`screenCandidate`).
* **Falsifiers** (`[GM-RMD-039]`, `[GM-RMD-040]`): at least one per applicable class, each complete; of the six
  outcomes only a replayed refutation defeats, and it removes the candidate (`applyOutcome`); no outcome is read as
  support, and absences do not accumulate (`applyOutcome_noRefutation`).
* **Ranking** (`[GM-RMD-041]`): an investigation order that changes no status or proof field (`rank_preserves`).
* **The package** (`[GM-RMD-042]`, `[GM-RMD-043]`): a partial package reports its exhausted stage, its unexamined
  count and its partial outcomes; a sealed package has research-candidate status, a null proof receipt and no
  promotion eligibility (`sealPackage`, `seal_fields`).
* **Promotion** (`[GM-RMD-044]`): only along the full chain of §75.4.1, never by falsifier survival, agreement or
  apparent novelty (`promote`).
* **Duplicates** (`[GM-RMD-045]`): a potential equivalence emits an obligation; with incomplete corpus coverage the
  novelty status stays open (`novelty`).
-/

@[expose] public section

namespace GaiMua.Conjecture

open Check Identity Universe

/-! ## The input -/

def kinds : List String :=
  ["type-mismatch", "missing-hypothesis", "unmet-side-condition", "nonzero-defect", "noncommuting-diagram",
   "failed-descent-compatibility", "nonunique-construction", "counterexample-in-model-class", "proof-state-dead-end",
   "resource-bound-exhaustion", "source-or-translation-ambiguity"]

def forces : List String :=
  ["refutes-claim-in-scope", "refutes-route-only", "blocks-theorem-application", "exposes-missing-data",
   "search-exhaustion-only"]

structure ObstructionIn where
  target : String
  operation : String
  objects : List String
  environment : String
  witness : String
  kind : String
  force : String
  faithful : Bool
  semanticsDigest : String
  deriving Repr

/-- `[GM-RMD-033]`, `[GM-RMD-034]`: an obstruction accepted as input, against the locked target digest. -/
@[gaimua_req "GM-RMD-033" "GM-RMD-034"]
def validateObstruction (locked : String) (o : ObstructionIn) : J Unit := do
  req (!o.target.isEmpty && !o.operation.isEmpty && !o.objects.isEmpty && !o.environment.isEmpty &&
    !o.witness.isEmpty && kinds.contains o.kind) "F-CJG-UNTYPED-OBSTRUCTION" "obstruction"
    "an obstruction names target, operation, objects, environment, a replayable witness and a registered kind"
  req (forces.contains o.force) "F-CJG-UNTYPED-OBSTRUCTION" "witness_semantics" "the logical force is one of five values"
  req (o.target == locked && o.semanticsDigest == locked) "F-CJG-TARGET-DIGEST-MISMATCH" "target"
    "the obstruction belongs to another claim or was computed under another target"
  req o.faithful "F-CJG-UNFAITHFUL-WITNESS" "witness" "the countermodel's interpretation is tied to the formal claim"

/-- An accepted obstruction is typed, of a registered kind and force, read against the locked target, faithful. -/
@[gaimua_req "GM-RMD-033" "GM-RMD-034"]
theorem validateObstruction_sound {l : String} {o : ObstructionIn} (h : validateObstruction l o = .ok ()) :
    o.kind ∈ kinds ∧ o.force ∈ forces ∧ o.target = l ∧ o.faithful = true := by
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨h2, h⟩ := req_bind_ok h
  obtain ⟨h3, h⟩ := req_bind_ok h
  have h4 := req_ok h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, beq_iff_eq] at h1 h2 h3
  exact ⟨h1.2, h2, h3.1, h4⟩

/-- `[GM-RMD-032]`: a claim inferred from the failure that produced a candidate. -/
@[gaimua_req "GM-RMD-032"]
def inferFromFailure (claim : String) : J Unit :=
  req (!["negation", "necessity", "naturalness", "novelty", "missing-hypothesis"].contains claim)
    "F-CJG-FORBIDDEN-TRANSFORM" "derivation" s!"a {claim} is not inferred from the failure that produced it"

/-! ## The candidate -/

def transforms : List String :=
  ["add-blocking-hypothesis", "weaken-conclusion", "existence-under-vanishing", "necessity", "sufficiency",
   "equivalence", "restrict-class", "defect-vanishes-on-subclass", "intermediate-lemma"]

def forbiddenTransforms : List String :=
  ["drop-hypothesis", "finite-to-unrestricted", "equality-to-isomorphism", "search-failure-as-premise"]

structure Candidate where
  derivation : String
  reportedSupported : Bool
  completeness : Bool
  implications : List (String × List String)
  transform : String
  scope : List String
  formal : String
  obligation : String
  dispatched : Bool
  deriving Repr

/-- `[GM-RMD-035]`–`[GM-RMD-038]`: a generated candidate against the authorised scope. -/
@[gaimua_req "GM-RMD-035" "GM-RMD-036" "GM-RMD-037" "GM-RMD-038"]
def screenCandidate (authorised : List String) (c : Candidate) : J Unit := do
  req (c.derivation == "grammatical" && !c.reportedSupported) "F-CJG-FORBIDDEN-TRANSFORM" "derivation"
    "membership in the generated set means only that the candidate was grammatically derived"
  req (!c.completeness || (c.implications.length == 2 && c.implications.all (!·.2.isEmpty))) "F-CJG-MISSING-FALSIFIER"
    "implications" "an obstruction-completeness candidate states both implications, each with its falsifiers"
  req (!forbiddenTransforms.contains c.transform) "F-CJG-FORBIDDEN-TRANSFORM" "transform"
    s!"the transformation {c.transform} is excluded by the grammar"
  req (transforms.contains c.transform) "F-CJG-FORBIDDEN-TRANSFORM" "transform" "the transformation is not registered"
  req (c.scope.all authorised.contains) "F-CJG-SCOPE-INFLATION" "scope" "the candidate exceeds the authorised context"
  req (!c.formal.isEmpty || !c.obligation.isEmpty) "F-CJG-ILL-TYPED-CANDIDATE" "formal_statement"
    "the candidate elaborates or carries a formalization obligation"
  req (!c.dispatched || !c.formal.isEmpty) "F-CJG-ILL-TYPED-CANDIDATE" "dispatch"
    "an unformalized candidate is not dispatched to a proof searcher as a fixed target"

/-- An accepted candidate is grammatical and unsupported by its seed, registered, within scope, and formal or
carrying an obligation. -/
@[gaimua_req "GM-RMD-035" "GM-RMD-036" "GM-RMD-037" "GM-RMD-038"]
theorem screenCandidate_sound {a : List String} {c : Candidate} (h : screenCandidate a c = .ok ()) :
    c.reportedSupported = false ∧ c.transform ∈ transforms ∧ (∀ s ∈ c.scope, s ∈ a) ∧
      (c.formal ≠ "" ∨ c.obligation ≠ "") := by
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨h4, h⟩ := req_bind_ok h
  obtain ⟨h5, h⟩ := req_bind_ok h
  obtain ⟨h6, -⟩ := req_bind_ok h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, List.all_eq_true, Bool.or_eq_true]
    at h1 h4 h5 h6
  refine ⟨h1.2, h4, h5, ?_⟩
  rcases h6 with h6 | h6
  · exact .inl (by simpa using h6)
  · exact .inr (by simpa using h6)

/-! ## Falsifiers and their outcomes -/

def falsifierClasses : List String :=
  ["small-model-search", "boundary-mutation", "adversarial-construction", "formal-negation-search",
   "literature-contradiction-retrieval", "independence-stress"]

structure Falsifier where
  cls : String
  bound : String
  checker : String
  faithfulness : String
  semantics : String
  deriving Repr

def Falsifier.complete (f : Falsifier) : Bool :=
  falsifierClasses.contains f.cls && !f.bound.isEmpty && !f.checker.isEmpty && !f.faithfulness.isEmpty &&
    !f.semantics.isEmpty

/-- `[GM-RMD-039]`: at least one complete falsifier from every applicable class. -/
@[gaimua_req "GM-RMD-039"]
def compileFalsifiers (applicable : List String) (fs : List Falsifier) : J Unit :=
  req (!fs.isEmpty && fs.all (·.complete) && applicable.all fun c => fs.any (·.cls == c)) "F-CJG-MISSING-FALSIFIER"
    "falsifiers" "every admitted candidate carries a complete falsifier from each applicable class"

/-- An accepted falsifier set is nonempty, complete, and covers every applicable class. -/
@[gaimua_req "GM-RMD-039"]
theorem compileFalsifiers_sound {ap : List String} {fs : List Falsifier} (h : compileFalsifiers ap fs = .ok ()) :
    fs ≠ [] ∧ (∀ f ∈ fs, f.complete = true) ∧ ∀ c ∈ ap, ∃ f ∈ fs, f.cls = c := by
  have := req_ok h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_true, beq_iff_eq] at this
  exact ⟨by simpa using this.1.1, this.1.2, this.2⟩

inductive Outcome where
  | replayedRefutation | refutationCandidate | noRefutationWithinBound | unfaithfulModel | unknown | timeout
  deriving DecidableEq, Repr

inductive Standing where
  | live | removed
  deriving DecidableEq, Repr

/-- The record of a candidate under test: its standing, its rank, and the outcomes it has met. -/
structure Under where
  standing : Standing
  rank : Nat
  outcomes : List Outcome
  deriving DecidableEq, Repr

/-- `[GM-RMD-040]`: only a replayed refutation defeats, and it removes; nothing else changes the standing. -/
@[gaimua_req "GM-RMD-040"]
def applyOutcome (u : Under) (o : Outcome) : Under :=
  if o == .replayedRefutation then { u with standing := .removed, outcomes := u.outcomes ++ [o] }
  else { u with outcomes := u.outcomes ++ [o] }

/-- A replayed refutation removes the candidate. -/
@[gaimua_req "GM-RMD-040"]
theorem applyOutcome_refutation (u : Under) : (applyOutcome u .replayedRefutation).standing = .removed := by
  simp [applyOutcome]

/-- **No accumulation.** Any other outcome — however often — leaves the standing and the rank as they were. -/
@[gaimua_req "GM-RMD-040"]
theorem applyOutcome_noRefutation (u : Under) (o : Outcome) (h : o ≠ .replayedRefutation) :
    (applyOutcome u o).standing = u.standing ∧ (applyOutcome u o).rank = u.rank := by
  simp [applyOutcome, h]

/-- `[GM-RMD-040]`: a reading drawn from the outcomes; support is never read, and a refuted candidate is not
retained at a lower rank. -/
@[gaimua_req "GM-RMD-040"]
def readOutcomes (u : Under) (reading : String) : J Unit := do
  req (!["supported", "probably-true", "confidence"].contains reading) "F-CJG-ABSENCE-AS-SUPPORT" "reading"
    "no refutation within a bound means exactly that, and absences do not accumulate"
  req (u.standing == .live || reading != "ranked-lower") "F-CJG-REFUTED-RETAINED" "standing"
    "a replayed refutation removes the candidate"

/-! ## Ranking and the package -/

/-- `[GM-RMD-041]`: a ranking assigns an investigation order and nothing else. -/
@[gaimua_req "GM-RMD-041"]
def rank (u : Under) (order : Nat) : Under := { u with rank := order }

/-- A ranking changes no standing and no outcome. -/
@[gaimua_req "GM-RMD-041"]
theorem rank_preserves (u : Under) (n : Nat) : (rank u n).standing = u.standing ∧ (rank u n).outcomes = u.outcomes :=
  ⟨rfl, rfl⟩

/-- `[GM-RMD-041]`: the grounds a ranking may read; frequency, agreement and novelty change no status. -/
@[gaimua_req "GM-RMD-041"]
def statusFrom (ground : String) : J Unit :=
  req (!["frequency", "agreement", "retrieval-novelty", "linguistic-novelty", "truth-probability"].contains ground)
    "F-CJG-FREQUENCY-AS-STATUS" "status" s!"{ground} does not alter an epistemic status or a proof field"

structure Package where
  status : String
  proofReceipt : Option String
  promotionEligible : Bool
  exhausted : Bool
  exhaustedStage : String
  unexamined : Option Nat
  partialOutcomes : List Outcome
  deriving DecidableEq, Repr

/-- `[GM-RMD-042]`, `[GM-RMD-043]`: seal a package; a generator cannot supply a proof receipt. -/
@[gaimua_req "GM-RMD-042" "GM-RMD-043"]
def sealPackage (exhausted : Bool) (stage : String) (unexamined : Option Nat) (partialOutcomes : List Outcome)
    (offeredReceipt : Option String) : J Package := do
  req offeredReceipt.isNone "F-CJG-RECEIPT-IMITATED" "proof_receipt_ref"
    "no producer receipt is a proof receipt; a generator cannot issue, imitate or infer one"
  req (!exhausted || (!stage.isEmpty && unexamined.isSome)) "F-CJG-PARTIAL-AS-COMPLETE" "unexamined"
    "an exhausted campaign reports its stage and its unexamined count"
  pure ⟨"research-candidate", none, false, exhausted, stage, unexamined, partialOutcomes⟩

/-- **The status ceiling.** A sealed package is a research candidate, with a null proof receipt and no promotion
eligibility; an exhausted one carries its unexamined count. -/
@[gaimua_req "GM-RMD-042" "GM-RMD-043"]
theorem seal_fields {e : Bool} {s : String} {n : Option Nat} {os : List Outcome} {r : Option String} {p : Package}
    (h : sealPackage e s n os r = .ok p) :
    p.status = "research-candidate" ∧ p.proofReceipt = none ∧ p.promotionEligible = false ∧
      (e = true → p.unexamined.isSome = true) := by
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨h2, h⟩ := req_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at h2
  refine ⟨rfl, rfl, rfl, fun he => ?_⟩
  rcases h2 with h2 | h2
  · simp_all
  · exact h2.2

/-! ## Promotion and duplicates -/

/-- The chain of §75.4.1. -/
def chain : List String :=
  ["research-candidate", "exact-formal-target", "target-fidelity-judgment", "proof-candidate",
   "independent-kernel-replay", "axiom-closure-check", "external-proof-receipt", "promotion-decision"]

/-- `[GM-RMD-044]`: promotion through the full chain; the four substitutes are refused. -/
@[gaimua_req "GM-RMD-044"]
def promote (links : List String) (substitutes : List String) : J Unit := do
  req (!substitutes.contains "falsifier-survival") "F-CJG-ABSENCE-AS-SUPPORT" "promotion"
    "passing every implemented falsifier leaves a conjecture a conjecture"
  req substitutes.isEmpty "F-CJG-FREQUENCY-AS-STATUS" "promotion"
    "agent agreement or apparent novelty is no link of the promotion chain"
  req (links == chain) "F-GAT-EVIDENCE-ABSENT" "chain" "promotion proceeds through the full chain of §75.4.1"

/-- An accepted promotion passed every link of the chain, in order, with no substitute. -/
@[gaimua_req "GM-RMD-044"]
theorem promote_sound {ls ss : List String} (h : promote ls ss = .ok ()) : ls = chain ∧ ss = [] := by
  obtain ⟨-, h⟩ := req_bind_ok h
  obtain ⟨h1, h⟩ := req_bind_ok h
  exact ⟨by simpa using req_ok h, by simpa using h1⟩

inductive Novelty where
  | duplicate | obligation (with_ : String) | open_
  deriving DecidableEq, Repr

/-- `[GM-RMD-045]`: the novelty outcome of a candidate. `exact`: a normalized duplicate under the same scope;
`potential`: a possibly equivalent statement with no proof; `coverageComplete`: the declared corpus coverage. -/
@[gaimua_req "GM-RMD-045"]
def novelty (exact : Option String) (potential : Option String) (coverageComplete : Bool) (claimNew : Bool) :
    J Novelty :=
  match exact, potential with
  | some _, _ => pure .duplicate
  | none, some q => pure (.obligation q)
  | none, none =>
    if claimNew && !coverageComplete then
      refuse "F-CJG-CORPUS-INCOMPLETENESS" "novelty" "with incomplete corpus coverage the novelty status stays open"
    else pure .open_

/-- A potential equivalence always yields an obligation, never a deletion or a novelty claim. -/
@[gaimua_req "GM-RMD-045"]
theorem novelty_potential (q : String) (c n : Bool) : novelty none (some q) c n = .ok (.obligation q) := rfl

/-! ## The state machine `SM-CONJECTURE-GENERATION` -/

inductive S where
  | schemaValidated | targetLocked | corpusValidated | budgetValidated | obstructionsReplayed | immediateFalsification
  | noAdmissibleObstruction | signaturesNormalized | candidatesGenerated | scopeScreened | elaborationScreened
  | falsifiersCompiled | cheapFalsifiersRun | duplicatesAnalysed | ranked | sealed | budgetExhausted | escalation
  deriving DecidableEq, Repr

def edges : List (S × S) :=
  [(.schemaValidated, .targetLocked), (.targetLocked, .corpusValidated), (.corpusValidated, .budgetValidated),
   (.budgetValidated, .obstructionsReplayed), (.obstructionsReplayed, .immediateFalsification),
   (.obstructionsReplayed, .noAdmissibleObstruction), (.obstructionsReplayed, .signaturesNormalized),
   (.signaturesNormalized, .candidatesGenerated), (.candidatesGenerated, .scopeScreened),
   (.scopeScreened, .elaborationScreened), (.elaborationScreened, .falsifiersCompiled),
   (.falsifiersCompiled, .cheapFalsifiersRun), (.cheapFalsifiersRun, .duplicatesAnalysed),
   (.duplicatesAnalysed, .ranked), (.ranked, .sealed), (.ranked, .budgetExhausted), (.ranked, .escalation)]

def path : List S → J Unit
  | a :: b :: rest =>
    req (edges.contains (a, b)) "F-GAT-TRANSITION-UNNAMED" "state" "the machine draws no such transition" >>= fun _ =>
      path (b :: rest)
  | _ => .ok ()

/-! ## Controls (decided by the kernel), one per conformance test of §75.10 -/

def code {α : Type} : J α → String
  | .error r => r.code
  | .ok _ => ""

def goodObs : ObstructionIn := ⟨"t", "glue", ["D"], "kernel", "w", "nonzero-defect", "refutes-route-only", true, "t"⟩
def goodCand : Candidate := ⟨"grammatical", false, false, [], "restrict-class", ["finite-fields"], "∀ ...", "", true⟩
def goodF : Falsifier := ⟨"small-model-search", "q ≤ 9", "kernel", "exact", "replayed-refutation defeats"⟩

/-- T-CJG-001 to T-CJG-008. -/
@[gaimua_req "GM-RMD-032" "GM-RMD-033" "GM-RMD-034" "GM-RMD-035" "GM-RMD-036" "GM-RMD-037" "GM-RMD-038" "GM-RMD-039"]
theorem controls_input :
    code (inferFromFailure "missing-hypothesis") = "F-CJG-FORBIDDEN-TRANSFORM" ∧
    code (validateObstruction "t" { goodObs with kind := "the prover got stuck" }) = "F-CJG-UNTYPED-OBSTRUCTION" ∧
    code (validateObstruction "t" { goodObs with faithful := false }) = "F-CJG-UNFAITHFUL-WITNESS" ∧
    code (validateObstruction "t" { goodObs with semanticsDigest := "other" }) = "F-CJG-TARGET-DIGEST-MISMATCH" ∧
    code (validateObstruction "t" goodObs) = "" ∧
    code (screenCandidate ["finite-fields"] { goodCand with completeness := true, implications := [("⇒", ["f"])] }) =
      "F-CJG-MISSING-FALSIFIER" ∧
    code (screenCandidate ["finite-fields"] { goodCand with transform := "drop-hypothesis" }) = "F-CJG-FORBIDDEN-TRANSFORM" ∧
    code (screenCandidate ["finite-fields"] { goodCand with scope := ["all-fields"] }) = "F-CJG-SCOPE-INFLATION" ∧
    code (screenCandidate ["finite-fields"] { goodCand with formal := "" }) = "F-CJG-ILL-TYPED-CANDIDATE" ∧
    code (screenCandidate ["finite-fields"] goodCand) = "" ∧
    code (compileFalsifiers ["small-model-search"] []) = "F-CJG-MISSING-FALSIFIER" ∧
    code (compileFalsifiers ["small-model-search"] [goodF]) = "" := by decide +kernel

/-- T-CJG-009 to T-CJG-014. -/
@[gaimua_req "GM-RMD-040" "GM-RMD-041" "GM-RMD-042" "GM-RMD-043" "GM-RMD-044" "GM-RMD-045"]
theorem controls_status :
    (applyOutcome ⟨.live, 3, []⟩ .replayedRefutation).standing = .removed ∧
    code (readOutcomes ⟨.live, 0, [.noRefutationWithinBound, .noRefutationWithinBound]⟩ "supported") =
      "F-CJG-ABSENCE-AS-SUPPORT" ∧
    code (readOutcomes ⟨.removed, 0, [.replayedRefutation]⟩ "ranked-lower") = "F-CJG-REFUTED-RETAINED" ∧
    code (statusFrom "frequency") = "F-CJG-FREQUENCY-AS-STATUS" ∧
    code (sealPackage true "falsifiers" none [] none) = "F-CJG-PARTIAL-AS-COMPLETE" ∧
    code (sealPackage false "" none [] (some "producer-receipt")) = "F-CJG-RECEIPT-IMITATED" ∧
    code (promote ["research-candidate"] ["falsifier-survival"]) = "F-CJG-ABSENCE-AS-SUPPORT" ∧
    code (promote ["research-candidate"] ["agent-agreement"]) = "F-CJG-FREQUENCY-AS-STATUS" ∧
    code (promote ["research-candidate"] []) = "F-GAT-EVIDENCE-ABSENT" ∧
    code (novelty none none false true) = "F-CJG-CORPUS-INCOMPLETENESS" ∧
    code (path [.schemaValidated, .targetLocked, .corpusValidated, .budgetValidated, .obstructionsReplayed,
      .signaturesNormalized, .candidatesGenerated, .scopeScreened, .elaborationScreened, .falsifiersCompiled,
      .cheapFalsifiersRun, .duplicatesAnalysed, .ranked, .sealed]) = "" ∧
    code (path [.obstructionsReplayed, .candidatesGenerated]) = "F-GAT-TRANSITION-UNNAMED" := by decide +kernel

end GaiMua.Conjecture
