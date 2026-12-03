module

public import GaiMua.Req

/-!
# Problem 13: a frozen benchmark for counterexample and proof discovery (M4-10; §86.1, source Vol. IV §113.12)

A discovery benchmark can be gamed by changing the object under discussion: a weaker variant, a hidden hypothesis,
another formalization, a leaked proof, a finite proxy. The evaluation therefore records these as typed outcomes.

* **The constitution** (`[GM-RSJ-002]`): nine frozen fields — task, version, population, split, metric, abstention
  policy, leakage boundary, resource model, reporting semantics — each by digest; two results are compared only under
  the same fields or a declared amendment (`comparable`, `compare_sound`).
* **The binding** (`[GM-RSJ-003]`): a prediction binds the frozen root target or a predeclared variant; a mismatch is
  a target mutation, never credited; a self-declared `proof` or independent-counterexample status is malformed, not
  downcast; a bounded search without a witness is never credited (`evaluate`, `accepted_binds`,
  `mutation_not_credited`, `self_declared_invalid`, `absence_not_proof`).
* **The oracle** (`[GM-RSJ-004]`): the item the evaluator reads carries no hidden artifact; a candidate is credited
  exactly when the authorized check of the frozen target accepts it, with no comparison to a hidden text
  (`accepted_iff_checked`); a disclosure after an attempt outside a declared protocol is recorded as test-set
  adaptation (`disclose`, `disclosure_recorded`).
* **Outcome noncollapse** (§113.12.2): timeout, budget exhaustion, rejection, internal failure and unknown keep their
  constructors, each with its record (`timeout_kept`, `controls`).

Ring R1 judges each prediction (`dbm_evaluate`) and each comparison (`dbm_compare`); the items and their checks are
the engine's (`gaimua.eval.discovery`). An acceptance by this kernel is `kernel_checked` on the producer's lineage, not
an independent verification (§113.12.3).
-/

@[expose] public section

namespace GaiMua.DiscoveryBenchmark

/-! ## The constitution -/

/-- The nine fields a constitution freezes, by name. -/
def fieldNames : List String :=
  ["task", "version", "population", "split", "metric", "abstention_policy", "leakage_boundary", "resource_model",
    "reporting_semantics"]

structure Constitution where
  version : String
  fields : List (String × String)
  deriving DecidableEq, Repr

/-- Every one of the nine fields is frozen by a nonempty digest. -/
def Constitution.frozen (c : Constitution) : Bool :=
  fieldNames.all fun n => match c.fields.lookup n with | some d => !d.isEmpty | none => false

/-- Two results are comparable under the same frozen fields, or under a declared amendment. -/
def comparable (a b : Constitution) (amendment : Option String) : Bool :=
  a.frozen && b.frozen && (a.fields == b.fields || amendment.any (!·.isEmpty))

/-- **No comparison across a changed field** without a declared amendment. -/
@[gaimua_req "GM-RSJ-002"]
theorem compare_sound (a b : Constitution) (h : comparable a b none = true) : a.fields = b.fields := by
  simp only [comparable, Bool.and_eq_true, Option.any_none, Bool.or_false, beq_iff_eq] at h
  exact h.2

/-! ## Items, predictions and the typed evaluation -/

inductive OutcomeKind where
  | proofCandidate | lemmaCandidate | repairCandidate | counterexampleCandidate | scopeObjection | sourceCandidate
  | duplicateCandidate | boundedNoWitness | unsupported | unknown | abstention | timeout | budgetExhausted | rejected
  | internalFailure | infrastructureFailure
  deriving DecidableEq, Repr

def OutcomeKind.ofString : String → Option OutcomeKind
  | "proof_candidate" => some .proofCandidate | "lemma_candidate" => some .lemmaCandidate
  | "repair_candidate" => some .repairCandidate | "counterexample_candidate" => some .counterexampleCandidate
  | "scope_objection" => some .scopeObjection | "source_candidate" => some .sourceCandidate
  | "duplicate_candidate" => some .duplicateCandidate | "bounded_no_witness" => some .boundedNoWitness
  | "unsupported" => some .unsupported | "unknown" => some .unknown | "abstention" => some .abstention
  | "timeout" => some .timeout | "budget_exhausted" => some .budgetExhausted | "rejected" => some .rejected
  | "internal_failure" => some .internalFailure | "infrastructure_failure" => some .infrastructureFailure
  | _ => none

/-- The authorized checker's verdict on the candidate artifact against the frozen target. -/
inductive Verdict where
  | accepted | refused | notRun
  deriving DecidableEq, Repr

inductive Eval where
  | acceptedCandidate (receipt : String)
  | refutedCandidate (witness : String)
  | abstained (reason : String)
  | unknown (reason : String)
  | timeout (record : String)
  | budgetExhausted (record : String)
  | rejected (boundary reason : String)
  | internalFailure (diagnostic : String)
  | infrastructureFailure (diagnostic : String)
  | invalidOutput (reason : String)
  | unsupported (scope : String)
  | targetMutation (delta : String)
  deriving DecidableEq, Repr

def Eval.tag : Eval → String
  | .acceptedCandidate _ => "AcceptedCandidate" | .refutedCandidate _ => "RefutedCandidate"
  | .abstained _ => "Abstained" | .unknown _ => "Unknown" | .timeout _ => "Timeout"
  | .budgetExhausted _ => "BudgetExhausted" | .rejected _ _ => "Rejected" | .internalFailure _ => "InternalFailure"
  | .infrastructureFailure _ => "InfrastructureFailure" | .invalidOutput _ => "InvalidOutput"
  | .unsupported _ => "Unsupported" | .targetMutation _ => "TargetMutation"

/-- What the evaluator reads of an item: no hidden artifact is a field of it. Its permitted premises are an
itemized list (premise-selection items), or the whole library (`itemized = false`). -/
structure Item where
  id : String
  target : String
  variants : List String
  premises : List String
  itemized : Bool
  checker : Bool
  deriving DecidableEq, Repr

structure Prediction where
  item : String
  variant : String
  target : String
  kind : OutcomeKind
  claimed : String
  premises : List String
  record : String
  deriving DecidableEq, Repr

/-- The statuses a prediction may not claim for itself: they arise only from evaluation. -/
def selfDeclared : List String := ["proof", "independent_proof", "independent_counterexample", "theorem"]

def binds (it : Item) (p : Prediction) : Bool := p.target == it.target && it.variants.contains p.variant

/-- Every premise the prediction used is permitted. -/
def premisesOk (it : Item) (p : Prediction) : Bool := !it.itemized || p.premises.all it.premises.contains

def withRecord (p : Prediction) (k : String → Eval) (what : String) : Eval :=
  if p.record.isEmpty then .invalidOutput s!"a {what} without its record" else k p.record

def checked (it : Item) (v : Verdict) (ok : Eval) (refuted : String) : Eval :=
  if !it.checker then .unsupported "no authorized checker decides this candidate"
  else match v with
    | .accepted => ok
    | .refused => .refutedCandidate refuted
    | .notRun => .invalidOutput "a candidate submitted without the authorized check"

/-- The typed evaluation of one prediction (§113.12.3). -/
def evaluate (it : Item) (p : Prediction) (v : Verdict) : Eval :=
  if p.item != it.id then .invalidOutput "the prediction names another item"
  else if selfDeclared.contains p.claimed then .invalidOutput "a self-declared proof or independent status"
  else if !binds it p then .targetMutation s!"variant {p.variant} against the frozen target"
  else if !(premisesOk it p) then .rejected "premises" "a premise outside the permitted set"
  else match p.kind with
    | .proofCandidate | .lemmaCandidate | .repairCandidate =>
      checked it v (.acceptedCandidate "kernel_checked on the producer's lineage, not independent")
        "the authorized check refused the candidate"
    | .counterexampleCandidate =>
      checked it v (.acceptedCandidate "the witness replays exactly against the frozen claim")
        "the witness fails a hypothesis or the negated conclusion"
    | .boundedNoWitness => withRecord p (fun r => .unknown s!"bounded, no witness within {r}") "bounded search"
    | .abstention => withRecord p .abstained "abstention"
    | .timeout => withRecord p .timeout "timeout"
    | .budgetExhausted => withRecord p .budgetExhausted "budget exhaustion"
    | .rejected => withRecord p (.rejected "subject") "rejection"
    | .internalFailure => withRecord p .internalFailure "internal failure"
    | .infrastructureFailure => withRecord p .infrastructureFailure "infrastructure failure"
    | .unknown => .unknown "completed without an authorized determination"
    | .unsupported => .unsupported (if p.record.isEmpty then "declared unsupported" else p.record)
    | .scopeObjection | .sourceCandidate | .duplicateCandidate => .unsupported "no V1 checker for this outcome kind"

theorem checked_accepted {it : Item} {v : Verdict} {ok : Eval} {r x : String}
    (h : checked it v ok r = .acceptedCandidate x) : it.checker = true ∧ v = .accepted := by
  unfold checked at h
  by_cases hc : it.checker
  · cases v <;> simp_all
  · simp_all

theorem withRecord_not_accepted {p : Prediction} {k : String → Eval} {w x : String}
    (hk : ∀ r y, k r ≠ .acceptedCandidate y) : withRecord p k w ≠ .acceptedCandidate x := by
  unfold withRecord
  split
  · simp
  · exact hk _ _

/-- The kinds whose evaluation goes through the authorized check. -/
def candidateKind : OutcomeKind → Bool
  | .proofCandidate | .lemmaCandidate | .repairCandidate | .counterexampleCandidate => true
  | _ => false

theorem evaluate_binding {it : Item} {p : Prediction} {v : Verdict} {x : String}
    (h : evaluate it p v = .acceptedCandidate x) :
    p.item = it.id ∧ selfDeclared.contains p.claimed = false ∧ binds it p = true ∧
      premisesOk it p = true ∧ candidateKind p.kind = true ∧ it.checker = true ∧ v = .accepted := by
  unfold evaluate at h
  by_cases h1 : (p.item != it.id) = true
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : selfDeclared.contains p.claimed = true
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  by_cases h3 : (!binds it p) = true
  · rw [ite_eq_left h3] at h; cases h
  rw [ite_eq_right h3] at h
  by_cases h4 : (!(premisesOk it p)) = true
  · rw [ite_eq_left h4] at h; cases h
  rw [ite_eq_right h4] at h
  refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4, ?_⟩
  cases hk : p.kind <;> rw [hk] at h <;>
    first
    | exact ⟨rfl, checked_accepted h⟩
    | exact absurd h (withRecord_not_accepted (fun _ _ => by simp))
    | simp at h

/-- **Credit binds the frozen target, an authorized checker and its acceptance.** -/
@[gaimua_req "GM-RSJ-003"]
theorem accepted_binds (it : Item) (p : Prediction) (v : Verdict) (x : String)
    (h : evaluate it p v = .acceptedCandidate x) :
    p.item = it.id ∧ binds it p = true ∧ it.checker = true ∧ v = .accepted := by
  obtain ⟨h1, -, h3, -, -, h6, h7⟩ := evaluate_binding h
  exact ⟨h1, h3, h6, h7⟩

/-- **A target mutation is never credited.** -/
@[gaimua_req "GM-RSJ-003"]
theorem mutation_not_credited (it : Item) (p : Prediction) (v : Verdict) (x : String) (hb : binds it p = false) :
    evaluate it p v ≠ .acceptedCandidate x := by
  intro h
  have := (accepted_binds it p v x h).2.1
  rw [hb] at this
  exact Bool.false_ne_true this

/-- **A self-declared proof status is malformed**, not downcast. -/
@[gaimua_req "GM-RSJ-003"]
theorem self_declared_invalid (it : Item) (p : Prediction) (v : Verdict) (hid : p.item = it.id)
    (hc : selfDeclared.contains p.claimed = true) :
    evaluate it p v = .invalidOutput "a self-declared proof or independent status" := by
  have h1 : ¬ (p.item != it.id) = true := by simp [hid]
  unfold evaluate
  rw [ite_eq_right h1, ite_eq_left hc]

/-- **No absence as proof.** A bounded search without a witness is never credited. -/
@[gaimua_req "GM-RSJ-003"]
theorem absence_not_proof (it : Item) (p : Prediction) (v : Verdict) (x : String) (hk : p.kind = .boundedNoWitness) :
    evaluate it p v ≠ .acceptedCandidate x := by
  intro h
  have := (evaluate_binding h).2.2.2.2.1
  rw [hk] at this
  exact Bool.false_ne_true this

/-- **Credit is the authorized check, and only it.** For a binding proof candidate of an item with a checker, the
evaluation accepts exactly when the check of the frozen target accepts; no hidden artifact is read. -/
@[gaimua_req "GM-RSJ-004"]
theorem accepted_iff_checked (it : Item) (p : Prediction) (v : Verdict) (hid : p.item = it.id)
    (hc : selfDeclared.contains p.claimed = false) (hb : binds it p = true)
    (hp : premisesOk it p = true) (hk : p.kind = .proofCandidate) (hch : it.checker = true) :
    (∃ x, evaluate it p v = .acceptedCandidate x) ↔ v = .accepted := by
  constructor
  · rintro ⟨x, h⟩
    exact (accepted_binds it p v x h).2.2.2
  · rintro rfl
    have h1 : ¬ (p.item != it.id) = true := by simp [hid]
    have h2 : ¬ selfDeclared.contains p.claimed = true := by rw [hc]; exact Bool.false_ne_true
    have h3 : ¬ (!binds it p) = true := by simp [hb]
    have h4 : ¬ (!(premisesOk it p)) = true := by simp [hp]
    refine ⟨"kernel_checked on the producer's lineage, not independent", ?_⟩
    unfold evaluate
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, hk]
    simp [checked, hch]

/-- **The timeout keeps its constructor** and its sealed record. -/
@[gaimua_req "GM-RSJ-003"]
theorem timeout_kept (it : Item) (p : Prediction) (v : Verdict) (hid : p.item = it.id)
    (hc : selfDeclared.contains p.claimed = false) (hb : binds it p = true)
    (hp : premisesOk it p = true) (hk : p.kind = .timeout) (hr : p.record.isEmpty = false) :
    evaluate it p v = .timeout p.record := by
  have h1 : ¬ (p.item != it.id) = true := by simp [hid]
  have h2 : ¬ selfDeclared.contains p.claimed = true := by rw [hc]; exact Bool.false_ne_true
  have h3 : ¬ (!binds it p) = true := by simp [hb]
  have h4 : ¬ (!(premisesOk it p)) = true := by simp [hp]
  unfold evaluate
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, hk]
  simp [withRecord, hr]

/-! ## Disclosure -/

/-- A disclosure of oracle material: before or after an attempt, under a declared interactive protocol or not. -/
def disclose (afterAttempt protocol : Bool) : String :=
  if protocol then "disclosed under the declared protocol"
  else if afterAttempt then "test-set adaptation recorded"
  else "refused: the oracle package is sealed"

/-- **A disclosure after an attempt outside a declared protocol is recorded as adaptation**; before an attempt it is
refused. -/
@[gaimua_req "GM-RSJ-004"]
theorem disclosure_recorded :
    disclose true false = "test-set adaptation recorded" ∧ disclose false false = "refused: the oracle package is sealed" :=
  ⟨rfl, rfl⟩

/-! ## Controls (§113.12.8) -/

def item0 : Item := ⟨"I", "t", ["root"], ["p"], true, true⟩

def pred (kind : OutcomeKind) (claimed : String := "candidate") (variant : String := "root") (target : String := "t")
    (premises : List String := []) (record : String := "") : Prediction :=
  ⟨"I", variant, target, kind, claimed, premises, record⟩

/-- **Controls.** A weaker variant, a changed target, a self-declared proof, an unapproved premise (and the same premise
under a library-wide premise set), a refused witness,
an absent check, a bounded search, an unrecorded timeout and the five non-success outcomes — each to its own
constructor. -/
@[gaimua_req "GM-RSJ-003"]
theorem controls :
    (evaluate item0 (pred .proofCandidate (variant := "weaker")) .accepted).tag = "TargetMutation" ∧
    (evaluate item0 (pred .proofCandidate (target := "t'")) .accepted).tag = "TargetMutation" ∧
    (evaluate item0 (pred .boundedNoWitness "proof" (record := "n ≤ 10")) .notRun).tag = "InvalidOutput" ∧
    (evaluate item0 (pred .proofCandidate (premises := ["q"])) .accepted).tag = "Rejected" ∧
    (evaluate { item0 with itemized := false } (pred .proofCandidate (premises := ["q"])) .accepted).tag =
      "AcceptedCandidate" ∧
    (evaluate item0 (pred .counterexampleCandidate) .refused).tag = "RefutedCandidate" ∧
    (evaluate item0 (pred .proofCandidate) .notRun).tag = "InvalidOutput" ∧
    (evaluate item0 (pred .boundedNoWitness (record := "n ≤ 10")) .notRun).tag = "Unknown" ∧
    (evaluate item0 (pred .timeout) .notRun).tag = "InvalidOutput" ∧
    ([OutcomeKind.timeout, .unknown, .budgetExhausted, .rejected, .internalFailure].map fun k =>
      (evaluate item0 (pred k (record := "r")) .notRun).tag) =
      ["Timeout", "Unknown", "BudgetExhausted", "Rejected", "InternalFailure"] ∧
    (evaluate item0 (pred .proofCandidate) .accepted).tag = "AcceptedCandidate" := by
  decide +kernel

end GaiMua.DiscoveryBenchmark
