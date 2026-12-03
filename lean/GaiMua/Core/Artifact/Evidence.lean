module

public import GaiMua.Core.Artifact.World
public import GaiMua.Core.Contracts.Outcome

/-!
# Evidence: receipts, certificates, status grounds, abstention and the outcome ledger (Chapters 1, 4, 8, 25)

The judgments a piece of evidence must pass before anything rests on it. The theorems: `E` rests only on an exact
checked source or an independently accepted proof; heuristic output enters only as a candidate at `R` or `C`; a
receipt is issued only on a fidelity judgment, a replay and a complete axiom closure that agree on the target and
the environment; failure, incident, uncertainty and abstention artifacts authorise nothing; and the published
outcome ledger lists every outcome class, including those whose count is zero.
-/

@[expose] public section

namespace GaiMua.Evidence

open Check Identity World

/-! ## Status grounds (§4, `[GM-STS-006]`, `[GM-KER-003]`, `[GM-KER-040]`) -/

/-- The grounds on which `E` may be requested: an exact checked source, or an independently accepted proof. -/
def eGrounds : List String := ["exact-checked-source", "independently-accepted-proof"]

@[gaimua_req "GM-STS-006" "GM-KER-040"]
def groundsForE (ground : String) : J Unit :=
  if eGrounds.contains ground then .ok ()
  else refuse "F-STS-E-WITHOUT-SOURCE" "ground" s!"'{ground}' is not a ground for E"

/-- Status E is admitted only on an exact checked source or an independently accepted proof. -/
@[gaimua_req "GM-STS-006"]
theorem groundsForE_ok (g : String) (h : groundsForE g = .ok ()) :
    g = "exact-checked-source" ∨ g = "independently-accepted-proof" := by
  unfold groundsForE at h
  split at h
  · rename_i hc; simpa [eGrounds] using hc
  · cases h

/-- The output of a statistical or heuristic component enters only as a candidate at `R` or `C`. -/
@[gaimua_req "GM-KER-003" "GM-KER-008"]
def admitHeuristic (status : Status) : J Unit :=
  if status == .R || status == .C then .ok ()
  else refuse "F-KER-STATISTICAL-AS-EVIDENCE" "status" "heuristic output is a candidate at R or C, never evidence"

/-- Heuristic output is admitted only as a candidate at status R or C. -/
@[gaimua_req "GM-KER-003"]
theorem admitHeuristic_ok (s : Status) (h : admitHeuristic s = .ok ()) : s = .R ∨ s = .C := by
  unfold admitHeuristic at h
  split at h
  · rename_i hc; simp only [Bool.or_eq_true, beq_iff_eq] at hc; exact hc
  · cases h

/-- An `E` statement binds its exact source, edition, locator, hypotheses and scope (`[GM-ART-057]`). -/
@[gaimua_req "GM-ART-057"]
def judgeSourceBinding (s : Json) : J Unit := check Shapes.sourceBinding s

/-- A status assertion is keyed on the full tuple, never on text alone (`[GM-STS-004]`). -/
@[gaimua_req "GM-STS-004" "GM-STS-013"]
def judgeStatusAssertion (a : Json) : J Unit := do
  match a.getStr? "status" with
  | some s => let _ ← lift (Status.ofWire s); pure ()
  | none => pure ()
  check Shapes.statusAssertion a

/-- The key of a claim: subject, aspect, world, scope, version and authority (`[GM-STS-004]`). -/
def claimKey (a : Json) : String :=
  Json.canonical (.arr (["subject_ref", "aspect", "world_ref", "scope", "version", "authority"].map fun k =>
    (a.get? k).getD .null))

/-! ## Receipts and certificates (§25) -/

@[gaimua_req "GM-ART-035"]
def judgeReceipt (r : Json) : J Unit := check Shapes.proofReceipt r

@[gaimua_req "GM-ART-038" "GM-ART-039"]
def judgeCertificate (c : Json) : J Unit := do
  check Shapes.failureCertificate c
  if c.getStr? "retryability" == some "RetryableWithDelta" && (c.get? "retry_delta").isNone then
    refuse "F-RCP-RETRY-UNJUDGED" "retry_delta" "RetryableWithDelta states the delta required"

@[gaimua_req "GM-ART-049"]
def judgeEnvironment (e : Json) : J Unit := check Shapes.pinnedEnvironment e

/-- An axiom closure presented as the axiom set of a proof must be complete (`[GM-ART-050]`). -/
@[gaimua_req "GM-ART-050"]
def judgeAxiomClosure (a : Json) : J Unit := do
  check Shapes.axiomClosure a
  if !isTrue a "complete" then
    refuse "F-RCP-AXIOM-CLOSURE-ABSENT" "complete" "an incomplete closure is not the axiom set of a proof"

/-- A replay pins clocks and randomness, and a divergence is classified (`[GM-ART-051]`, `[GM-ART-052]`). -/
@[gaimua_req "GM-ART-051" "GM-ART-052" "GM-KER-037"]
def judgeReplay (manifest judgment : Json) : J Unit := do
  check Shapes.replayManifest manifest
  if !isTrue ((manifest.get? "clocks").getD .null) "pinned" then
    refuse "F-RCP-UNREPLAYABLE" "clocks" "the replay manifest pins the clocks"
  check Shapes.replayJudgment judgment
  if judgment.getStr? "outcome" == some "DIVERGED" &&
      !(["harness", "substantive"].contains ((judgment.getStr? "divergence_class").getD "")) then
    refuse "F-RCP-UNREPLAYABLE" "divergence_class" "a divergence is classified as harness-level or substantive"

@[gaimua_req "GM-ART-037"]
def judgeReceiptUse (u : Json) : J Unit := check Shapes.receiptUse u

/-- `IssueProofReceipt`: a fidelity judgment, a replay result and a complete axiom closure, present and mutually
consistent on the target and the environment, and the replay matched (`[GM-KER-033]`, `[GM-KER-023]`). -/
@[gaimua_req "GM-KER-033" "GM-KER-023"]
def issueReceipt (fidelity replay closure : Json) : J Unit := do
  if fidelity matches .null then refuse "F-RCP-FIELD-ABSENT" "fidelity" "the fidelity judgment is absent"
  if replay matches .null then refuse "F-RCP-FIELD-ABSENT" "replay" "the replay result is absent"
  if closure matches .null then refuse "F-RCP-AXIOM-CLOSURE-ABSENT" "axiom_closure" "the axiom closure is absent"
  if fidelity.getStr? "verdict" != some "Faithful" then
    refuse "F-RCP-FIELD-ABSENT" "fidelity.verdict" "fidelity must be judged before a receipt"
  if replay.getStr? "outcome" != some "MATCH" then refuse "F-RCP-UNREPLAYABLE" "replay.outcome" "the replay did not match"
  judgeAxiomClosure closure
  let t := fidelity.getStr? "target_hash"
  if t.isNone || replay.getStr? "target_hash" != t then
    refuse "F-RCP-IDENTIFIER-INEXACT" "target_hash" "the judgments name different targets"
  if replay.getStr? "environment_id" != closure.getStr? "environment_ref" || (replay.getStr? "environment_id").isNone then
    refuse "F-RCP-IDENTIFIER-INEXACT" "environment_id" "the replay and the axiom closure name different environments"

@[gaimua_req "GM-ART-055"]
def judgeEvidenceBundle (b : Json) (asEstablishing : Bool) : J Unit := do
  check Shapes.evidenceBundle b
  if asEstablishing then
    refuse "F-PRM-VALIDITY-AS-PROMOTION" "role" "an evidence bundle supports a claim; it does not establish it"

@[gaimua_req "GM-ART-054"]
def judgeFreshness (f : Json) (selfAsserted : Bool) : J Unit := do
  if selfAsserted then refuse "F-RCP-FIELD-ABSENT" "judge" "a currency assertion is not its own freshness judgment"
  check Shapes.freshnessJudgment f

/-! ## Terminals, abstention, uncertainty and the ledger (§8) -/

/-- The six terminals; silence is not one (`[GM-ART-003]`, `[GM-ART-005]`). -/
@[gaimua_req "GM-ART-003" "GM-ART-005"]
theorem six_terminals_distinct : Outcome.tags.length = 6 ∧ Outcome.tags.Nodup := ⟨rfl, Outcome.tags_nodup⟩

/-- What an outcome may be recorded as: a timeout is never an absence, a component failure never an absence of a
regression, an unsupported context never generality (`[GM-ART-004]`). -/
@[gaimua_req "GM-ART-004"]
def recordAs (outcomeTag reading : String) : J Unit :=
  if outcomeTag == "Timeout" && reading == "absence" then
    refuse "F-ABS-TIMEOUT-AS-ABSENCE" "reading" "a timeout is not the absence of the object searched for"
  else if outcomeTag == "InternalFailure" && reading == "no-regression" then
    refuse "F-ABS-FAILURE-AS-NO-REGRESSION" "reading" "a component failure is not the absence of a regression"
  else if outcomeTag == "Rejection" && reading == "generality" then
    refuse "F-ABS-UNSUPPORTED-AS-GENERALITY" "reading" "an unsupported context is not evidence of generality"
  else .ok ()

@[gaimua_req "GM-ART-006" "GM-ART-060" "GM-ART-061" "GM-ART-062"]
def judgeAbstention (a : Json) : J Unit := check Shapes.abstentionRecord a

@[gaimua_req "GM-ART-009" "GM-ART-063"]
def judgeUncertainty (u : Json) (instanceInSupport : Bool) : J Unit := do
  if (u.get? "attached_to_status").isSome then
    refuse "F-ABS-UNCERTAINTY-AS-CONFIDENCE" "attached_to_status" "an uncertainty record is not a confidence on a status"
  check Shapes.uncertaintyRecord u
  if !instanceInSupport then
    refuse "F-ABS-UNCERTAINTY-AS-CONFIDENCE" "support_region" "no estimate outside the recorded support region"

@[gaimua_req "GM-ART-064"]
def judgeTypedFailure (f : Json) : J Unit := do
  check Shapes.typedFailure f
  if f.getStr? "detected_by" == f.getStr? "subject_producer" then
    refuse "F-ABS-SILENT-TERMINAL" "detected_by" "the detecting party is recorded separately from the producer"

@[gaimua_req "GM-ART-058"]
def judgeArchitectureFailure (f : Json) : J Unit := check Shapes.architectureFailure f

@[gaimua_req "GM-ART-065"]
def judgeFailureBundle (b : Json) : J Unit := check Shapes.failureBundle b

@[gaimua_req "GM-ART-066"]
def judgeSelectiveEvaluation (e : Json) : J Unit := check Shapes.selectiveEvaluation e

/-- The kinds of artifact with no authorisation effect (`[GM-ART-008]`). -/
def inertKinds : List String := ["failure", "incident", "uncertainty", "abstention"]

/-- An act grounded in an artifact of an inert kind is refused, whatever the act. -/
@[gaimua_req "GM-ART-008"]
def actOnArtifact (kind act : String) : J Unit :=
  if inertKinds.contains kind then
    refuse "F-ABS-ARTIFACT-AUTHORITY" "authorisation_effect" s!"a {kind} artifact cannot {act}; its effect is None"
  else .ok ()

/-- An act grounded in a failure, incident, uncertainty or abstention artifact is never permitted. -/
@[gaimua_req "GM-ART-008"]
theorem inert_authorises_nothing (k a : String) (hk : k ∈ inertKinds) : actOnArtifact k a ≠ .ok () := by
  unfold actOnArtifact
  simp [refuse, hk]

/-- The published ledger: a count for every class of the design, zero counts included (`[GM-ART-007]`,
`[GM-CNF-004]`). -/
@[gaimua_req "GM-ART-007" "GM-CNF-004"]
def ledger (classes : List String) (outcomes : List String) : List (String × Nat) :=
  classes.map fun c => (c, outcomes.count c)

/-- The published ledger has one entry for every outcome class of the design, zero counts included. -/
@[gaimua_req "GM-ART-007" "GM-CNF-004"]
theorem ledger_lists_every_class (classes outcomes : List String) : (ledger classes outcomes).map (·.1) = classes := by
  induction classes with
  | nil => rfl
  | cons c cs ih => simp only [ledger, List.map_cons] at ih ⊢; rw [ih]

end GaiMua.Evidence
