module

public import GaiMua.Core.Artifact.Identity
public import GaiMua.Core.Status.Code

/-!
# Status governance, publication, the governed state and the chain of non-implications (Chapters 4 and 5)

* The **status governance machine** (§4.7) runs `REQUEST_RECORDED → REQUEST_TYPE_CHECKED → DOSSIER_ASSEMBLED →
  ELIGIBILITY_CHECKED → {ELIGIBLE, INELIGIBLE, UNDETERMINED} → {AUTHORIZED, REJECTED, NARROWED}`. Eligibility (a
  machine stage) and disposition (an authority stage) are different states, so no single step computes both
  (`machine_eligibility_separate`); an unassessable dossier is `UNDETERMINED` (`eligibility_undetermined`), and
  narrowing is a disposition of its own.
* The **publication machine** (§4.8) seals the manifest before review and admits `DEFERRED` beside `REJECTED`.
* The **governed state** (§4.6) is six independent axes; replacing one leaves the other five unchanged
  (`governed_axes_independent`), and a report never collapses validation, coherence and status into one field.
* The **chain of non-implications** (Chapter 5): completion does not establish validity, validity does not establish
  promotion, promotion does not establish publication; each link needs its own kind of input (`chain_link_needs`).
* The **promotion replay lifecycle** (§5.9) seals the subject before the manifest and has no terminal meaning
  "current" (`no_currency_terminal`).
-/

@[expose] public section

namespace GaiMua.Governance

open Check Identity

/-! ## The status governance machine (§4.7) -/

def statusMachine : Machine := ⟨"status-governance", [
  ("REQUEST_RECORDED", "REQUEST_TYPE_CHECKED"), ("REQUEST_TYPE_CHECKED", "DOSSIER_ASSEMBLED"),
  ("DOSSIER_ASSEMBLED", "ELIGIBILITY_CHECKED"),
  ("ELIGIBILITY_CHECKED", "ELIGIBLE"), ("ELIGIBILITY_CHECKED", "INELIGIBLE"), ("ELIGIBILITY_CHECKED", "UNDETERMINED"),
  ("ELIGIBLE", "AUTHORIZED"), ("ELIGIBLE", "REJECTED"), ("ELIGIBLE", "NARROWED"),
  ("INELIGIBLE", "REJECTED"), ("UNDETERMINED", "REJECTED"), ("UNDETERMINED", "NARROWED")],
  ["AUTHORIZED", "REJECTED", "NARROWED"]⟩

def eligibilityOutcomes : List String := ["ELIGIBLE", "INELIGIBLE", "UNDETERMINED"]
def dispositions : List String := ["AUTHORIZED", "REJECTED", "NARROWED"]

/-- No transition goes from a pre-eligibility state straight to a disposition: eligibility is its own stage. -/
@[gaimua_req "GM-PRM-021"]
theorem machine_eligibility_separate :
    ∀ tr ∈ statusMachine.transitions, tr.2 ∈ dispositions → tr.1 ∈ eligibilityOutcomes := by decide

/-- `UNDETERMINED` is reachable from the eligibility check, and `NARROWED` is a disposition distinct from
authorisation and rejection. -/
@[gaimua_req "GM-PRM-022" "GM-PRM-023"]
theorem eligibility_undetermined :
    ("ELIGIBILITY_CHECKED", "UNDETERMINED") ∈ statusMachine.transitions ∧
    "NARROWED" ∈ dispositions ∧ "NARROWED" ≠ "AUTHORIZED" ∧ "NARROWED" ≠ "REJECTED" := by decide

/-- The eligibility of a dossier: `UNDETERMINED` whenever one of its inputs could not be assessed, never coerced
into eligible or ineligible (`[GM-PRM-022]`). -/
@[gaimua_req "GM-PRM-022"]
def eligibility (assessable : Bool) (eligible : Bool) : String :=
  if !assessable then "UNDETERMINED" else if eligible then "ELIGIBLE" else "INELIGIBLE"

@[gaimua_req "GM-PRM-022"]
theorem unassessable_undetermined (e : Bool) : eligibility false e = "UNDETERMINED" := rfl

/-- A recorded status-governance history: a path of the machine from its initial state. -/
@[gaimua_req "GM-PRM-021"]
def statusHistory (xs : List String) : J Unit :=
  match xs with
  | [] => refuse "F-GAT-DECISION-UNRECORDED" "history" "a status change has a recorded history"
  | x :: rest =>
    if x != "REQUEST_RECORDED" then refuse "F-SLF-FLOW-SHORTCUT" "history" "the history begins at REQUEST_RECORDED"
    else
      let pairs := (x :: rest).zip rest
      match pairs.find? (fun p => !statusMachine.transitions.contains p) with
      | some (a, b) => refuse "F-SLF-FLOW-SHORTCUT" "history" s!"the status machine names no step {a} → {b}"
      | none => .ok ()

/-! ## The publication machine (§4.8) -/

def publicationMachine : Machine := ⟨"publication", [
  ("CONTENT_MANIFEST_DRAFTED", "CONTENT_MANIFEST_VALIDATED"), ("CONTENT_MANIFEST_VALIDATED", "CONTENT_MANIFEST_SEALED"),
  ("CONTENT_MANIFEST_SEALED", "HUMAN_REVIEWED"), ("HUMAN_REVIEWED", "AUTHORIZED"), ("HUMAN_REVIEWED", "REJECTED"),
  ("HUMAN_REVIEWED", "DEFERRED"), ("AUTHORIZED", "RENDERED")], ["RENDERED", "REJECTED", "DEFERRED"]⟩

/-- Review happens only on a sealed manifest, and `DEFERRED` is a disposition distinct from `REJECTED`. -/
@[gaimua_req "GM-PRM-024" "GM-PRM-025"]
theorem review_after_seal :
    (∀ tr ∈ publicationMachine.transitions, tr.2 = "HUMAN_REVIEWED" → tr.1 = "CONTENT_MANIFEST_SEALED") ∧
    ("HUMAN_REVIEWED", "DEFERRED") ∈ publicationMachine.transitions ∧ "DEFERRED" ≠ "REJECTED" := by decide

/-- A publication: the reviewed manifest was sealed, and the authorisation binds its digest (`[GM-PRM-024]`,
`[GM-PRM-020]`). -/
@[gaimua_req "GM-PRM-024" "GM-PRM-020"]
def publish (manifestSealed : Bool) (sealedDigest authorisedDigest publishedDigest : String) : J Unit :=
  if !manifestSealed then refuse "F-PRM-PROMOTION-AS-PUBLICATION" "manifest" "a manifest is sealed before human review"
  else if authorisedDigest != sealedDigest then
    refuse "F-PRM-PROMOTION-AS-PUBLICATION" "authorisation" "the authorisation binds another digest than the sealed one"
  else if publishedDigest != sealedDigest then
    refuse "F-PRM-PROMOTION-AS-PUBLICATION" "manifest_digest" "the published content differs from the authorised manifest"
  else .ok ()

/-! ## The governed state (§4.6) and the combined indicator (§4.5) -/

/-- The six axes of a governed state. -/
structure GovernedState where
  lifecycle : String
  validation : String
  status : List String
  evidence : List String
  coherence : String
  freshness : String
  deriving DecidableEq

def axes : List String :=
  ["artifact_lifecycle", "validation_disposition", "epistemic_status_assertions", "evidence_dispositions",
   "coherence_disposition", "freshness_disposition"]

/-- Replacing the validation axis leaves the other five unchanged; the same holds for each axis, by the structure
update (`[GM-STS-012]`, `[GM-STS-011]`, `[GM-KER-026]`). -/
@[gaimua_req "GM-STS-012" "GM-STS-011" "GM-KER-026"]
theorem governed_axes_independent (g : GovernedState) (v : String) :
    let g' := { g with validation := v }
    g'.lifecycle = g.lifecycle ∧ g'.status = g.status ∧ g'.evidence = g.evidence ∧ g'.coherence = g.coherence ∧
      g'.freshness = g.freshness := by
  simp

/-- Keys that collapse the axes into one indicator. -/
def combinedKeys : List String := ["quality", "quality_score", "overall", "health", "combined_status", "indicator"]

/-- A governed-state record or report: the six axes as separate fields, and no combined indicator
(`[GM-STS-010]`, `[GM-STS-011]`, `[GM-STS-012]`, `[GM-KER-026]`). -/
@[gaimua_req "GM-STS-010" "GM-STS-011" "GM-STS-012" "GM-KER-026"]
def judgeGovernedState (g : Json) : J Unit := do
  match combinedKeys.find? (fun k => (g.get? k).isSome) with
  | some k => refuse "F-STS-COLLAPSED-REPORT" k "validation, coherence and status are reported as separate fields"
  | none => pure ()
  match axes.find? (fun k => (g.get? k).isNone) with
  | some k => refuse "F-STS-COLLAPSED-REPORT" k s!"the governed state lacks its {k} axis"
  | none => pure ()
  -- the status axis holds status codes only, and the validation axis no status
  match (Check.strList g "epistemic_status_assertions").find? (fun s => !(Status.ofWire s).isOk) with
  | some s => let _ ← lift (Status.ofWire s)
  | none => pure ()
  let v := (g.getStr? "validation_disposition").getD ""
  if (Status.ofWire v).isOk || v.toList.contains '/' then
    refuse "F-STS-COLLAPSED-REPORT" "validation_disposition" "the validation axis does not encode a status"

/-! ## The chain of non-implications (Chapter 5) -/

/-- The four links: completion, validity, promotion, publication. -/
inductive Link where
  | validity | promotion | publication
  deriving DecidableEq, Repr

/-- The only kind of input that grounds each link. -/
def Link.needs : Link → String
  | .validity => "kernel-receipt"
  | .promotion => "gate-grant"
  | .publication => "publication-authorisation"

def Link.name : Link → String
  | .validity => "validity"
  | .promotion => "promotion"
  | .publication => "publication"

def Link.refusal : Link → String
  | .validity => "F-PRM-COMPLETION-AS-VALIDITY"
  | .promotion => "F-PRM-VALIDITY-AS-PROMOTION"
  | .publication => "F-PRM-PROMOTION-AS-PUBLICATION"

/-- Step along the chain: the ground offered must be the link's own input (`[GM-PRM-004]`, `[GM-PRM-001]`). -/
@[gaimua_req "GM-PRM-004" "GM-PRM-001"]
def chainStep (l : Link) (ground : String) : J Unit :=
  if ground == l.needs then .ok ()
  else refuse l.refusal "ground" s!"{ground} is not a ground for {l.name}; it needs {l.needs}"

/-- Each link is grounded only by its own input; in particular the output of the previous link never suffices. -/
@[gaimua_req "GM-PRM-004" "GM-PRM-001"]
theorem chain_link_needs (l : Link) (g : String) (h : chainStep l g = .ok ()) : g = l.needs := by
  unfold chainStep at h
  split at h
  · rename_i he; simpa using he
  · cases h

theorem chain_distinct_inputs : [Link.validity.needs, Link.promotion.needs, Link.publication.needs].Nodup := by decide

/-! ## The promotion replay lifecycle (§5.9) -/

def promotionReplayMachine : Machine := ⟨"promotion-replay", [
  ("REQUEST_DRAFTED", "SUBJECT_SEALED"), ("SUBJECT_SEALED", "MANIFEST_SEALED"),
  ("MANIFEST_SEALED", "EVIDENCE_PACKAGE_COMPLETED"), ("EVIDENCE_PACKAGE_COMPLETED", "APPLIED"),
  ("MANIFEST_SEALED", "INDEPENDENCE_FAILED"), ("MANIFEST_SEALED", "MANIFEST_MISMATCHED"),
  ("EVIDENCE_PACKAGE_COMPLETED", "DENIED"), ("EVIDENCE_PACKAGE_COMPLETED", "DEFERRED"),
  ("EVIDENCE_PACKAGE_COMPLETED", "REPLAY_DIVERGED"), ("APPLIED", "RETRACTED"), ("APPLIED", "SUPERSEDED")],
  ["INDEPENDENCE_FAILED", "MANIFEST_MISMATCHED", "DENIED", "DEFERRED", "REPLAY_DIVERGED", "RETRACTED", "SUPERSEDED"]⟩

/-- The subject is sealed before the manifest, and no state of the lifecycle means "current". -/
@[gaimua_req "GM-PRM-031"]
theorem no_currency_terminal :
    (∀ tr ∈ promotionReplayMachine.transitions, tr.2 = "MANIFEST_SEALED" → tr.1 = "SUBJECT_SEALED") ∧
    (∀ tr ∈ promotionReplayMachine.transitions, tr.2 ≠ "CURRENT" ∧ tr.1 ≠ "CURRENT") := by decide

/-- A promotion-replay history: seal order, and no currency state. -/
@[gaimua_req "GM-PRM-031"]
def promotionReplayHistory (xs : List String) : J Unit :=
  if xs.contains "CURRENT" then refuse "F-PRM-DOSSIER-SIGNED" "lifecycle" "currency is computed, never a state"
  else match (xs.zip xs.tail).find? (fun p => !promotionReplayMachine.transitions.contains p) with
    | some (a, b) => refuse "F-PRM-DOSSIER-SIGNED" "lifecycle" s!"the promotion replay lifecycle names no step {a} → {b}"
    | none => .ok ()

end GaiMua.Governance
