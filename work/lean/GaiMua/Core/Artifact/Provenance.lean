module

public import GaiMua.Core.Artifact.Evidence

/-!
# Citations, provenance links, antecedence, migrations, and the judgments that remain of Parts I and III

* `ResolveCitation` judges a locator against a pinned snapshot; retrieval rank and filename resemblance are not
  locator judgments, and an acceptance holds only for the snapshot it was verified against (`[GM-KER-032]`,
  `[GM-KER-036]`; `acceptance_scoped`).
* `LinkProvenance` records a directed edge; an inverse edge is refused, and a provenance edge is never evidence
  (`[GM-KER-031]`).
* A receipt or certificate references only artifacts antecedent to it, and an issued one is never amended
  (`[GM-ART-040]`); a failure certificate is not an obstruction record and a world deficiency is not a procedure
  failure (`[GM-ART-041]`).
* A migration satisfies every condition of the compatibility law (`[GM-ART-068]`; `migration_ok`).
* An uncertainty estimate never discharges a mathematical obligation (`[GM-ART-010]`).
* Authority identities act only within their allowed set; a translation witness is used only in its direction;
  a dependency admission carries its seven fields; a retraction its four (`[GM-PRM-019]`, `[GM-KER-041]`,
  `[GM-STS-008]`, `[GM-ART-056]`); relation strength and status are recorded independently (`[GM-STS-007]`).
-/

@[expose] public section

namespace GaiMua.Provenance

open Check Identity
open World (isTrue)

/-! ## Citations -/

/-- Judge a locator: against a pinned snapshot only, by locator resolution only (`[GM-KER-032]`). -/
@[gaimua_req "GM-KER-032"]
def resolveCitation (c : Json) : J Json := do
  let snap := (c.getStr? "snapshot_digest").getD ""
  if !isDigest snap then refuse "F-REG-SNAPSHOT-UNNAMED" "snapshot_digest" "a locator is judged against a pinned snapshot"
  match c.getStr? "method" with
  | some "locator-resolution" => pure ()
  | some m => refuse "F-STS-E-WITHOUT-SOURCE" "method" s!"{m} is not a locator judgment"
  | none => refuse "F-STS-E-WITHOUT-SOURCE" "method" "the judgment names its method"
  if !isTrue c "found_on_page" then
    refuse "F-STS-E-WITHOUT-SOURCE" "locator" "the locator does not resolve in the pinned snapshot"
  return .obj [("verdict", .str "LOCATOR_VERIFIED"), ("snapshot_digest", .str snap)]

/-- An acceptance holds for the snapshot it was verified against, and for no other (`[GM-KER-036]`). -/
@[gaimua_req "GM-KER-036"]
def acceptanceHolds (acceptedSnapshot currentSnapshot : String) : Bool := acceptedSnapshot == currentSnapshot

/-- Moving the pinned snapshot ends the acceptance. -/
@[gaimua_req "GM-KER-036"]
theorem acceptance_scoped (a b : String) (h : a ≠ b) : acceptanceHolds a b = false := by
  simp [acceptanceHolds, h]

/-! ## Provenance links -/

/-- Record a directed provenance edge; the inverse relation and evidential use are refused (`[GM-KER-031]`). -/
@[gaimua_req "GM-KER-031"]
def linkProvenance (e : Json) (existing : List Json) (asEvidence : Bool) : J Unit := do
  check Shapes.provenanceEdge e
  if asEvidence then refuse "F-PRM-VALIDITY-AS-PROMOTION" "edge" "a provenance edge carries no evidential authority"
  if (e.getStr? "edge_type").any (·.endsWith "-inverse") then
    refuse "F-ENV-EDGE-UNTYPED" "edge_type" "no inverse relation is recorded; an edge is directed"
  let rev := existing.any fun x =>
    x.getStr? "antecedent" == e.getStr? "consequent" && x.getStr? "consequent" == e.getStr? "antecedent" &&
      x.getStr? "edge_type" == e.getStr? "edge_type"
  if rev then refuse "F-ENV-EDGE-UNTYPED" "antecedent" "the inverse of a recorded edge is not recorded"

/-! ## Antecedence and kinds -/

/-- Every reference of a receipt or certificate is antecedent to it: issued strictly before it (`[GM-ART-040]`). -/
@[gaimua_req "GM-ART-040"]
def judgeAntecedence (issuedAt : Nat) (refs : List (String × Nat)) : J Unit :=
  match refs.find? (fun r => r.2 ≥ issuedAt) with
  | some (r, _) => refuse "F-RCP-CONSUMER-REFERENCED" "refs" s!"{r} is not antecedent to the receipt"
  | none => .ok ()

@[gaimua_req "GM-ART-040"]
theorem antecedence_ok (t : Nat) (refs : List (String × Nat)) (h : judgeAntecedence t refs = .ok ()) :
    ∀ r ∈ refs, r.2 < t := by
  unfold judgeAntecedence at h
  split at h
  · cases h
  · rename_i hn
    intro r hr
    have := List.find?_eq_none.mp hn r hr
    simpa using this

/-- An issued receipt or certificate is never amended (`[GM-ART-040]`). -/
@[gaimua_req "GM-ART-040"]
def amendIssued (_id : String) : J Unit :=
  refuse "F-RCP-CONSUMER-REFERENCED" "receipt" "an issued receipt is never amended; the forward view is reconstructed"

/-- Constructors that describe a deficiency of the admitted world, not of the procedure (`[GM-ART-041]`). -/
def worldDeficiencies : List String := ["MissingConstruction", "ExpressivityPressure"]

/-- A failure certificate never records a world deficiency; that is an obstruction record (`[GM-ART-041]`). -/
@[gaimua_req "GM-ART-041"]
def classify (kind constructor : String) : J Unit :=
  if kind == "FailureCertificate" && worldDeficiencies.contains constructor then
    refuse "F-RCP-OBSTRUCTION-AS-FAILURE" "failure_constructor"
      s!"{constructor} is a deficiency of the world: an ObstructionArtifact, not a failure certificate"
  else if kind == "ObstructionArtifact" && !worldDeficiencies.contains constructor then
    refuse "F-RCP-OBSTRUCTION-AS-FAILURE" "kind" s!"{constructor} is a failure of the procedure, not an obstruction"
  else .ok ()

/-! ## Migrations (§26.8) -/

def compatibilityConditions : List String :=
  ["total_on_declared_fragment", "emits_new_canonical_artifact", "preserves_lineage", "records_losses_and_defaults",
   "passes_successor_validators"]

/-- The compatibility law: every condition holds, nothing is rewritten in place, and each subject-bound receipt is
replayed or carried by a policy-accepted transport witness (`[GM-ART-068]`). -/
@[gaimua_req "GM-ART-068"]
def judgeMigration (m : Json) : J Unit := do
  match compatibilityConditions.find? (fun c => !isTrue m c) with
  | some c => refuse "F-REG-JUDGMENT-ABSENT" c s!"the migration does not satisfy {c}"
  | none => pure ()
  if isTrue m "rewrites_in_place" then
    refuse "F-ENV-SEALED-MUTATED" "rewrites_in_place" "a migration emits a successor; it never rewrites in place"
  for r in (m.getArr? "receipts").getD [] do
    if !(isTrue r "replayed" || isTrue r "transport_witness_accepted") then
      refuse "F-REG-JUDGMENT-ABSENT" "receipts" "a receipt is carried to the successor only replayed or by an accepted witness"

/-! ## Uncertainty and obligations -/

/-- An obligation of Part II or Part VII is discharged only by a proof or a certificate, never by an uncertainty
estimate, a failure handler or an abstention (`[GM-ART-010]`). -/
@[gaimua_req "GM-ART-010"]
def dischargeObligation (evidenceKind : String) : J Unit :=
  if evidenceKind == "kernel-proof" || evidenceKind == "checked-certificate" then .ok ()
  else refuse "F-ABS-UNCERTAINTY-AS-CONFIDENCE" "evidence" s!"{evidenceKind} does not discharge a mathematical obligation"

/-! ## Authority identities, witnesses, admissions, retractions, relation strength -/

/-- An authority acts only on its allowed inputs with its allowed dispositions (`[GM-PRM-019]`). -/
@[gaimua_req "GM-PRM-019"]
def authorityAct (identity : Json) (input disposition : String) : J Unit := do
  check Shapes.authorityIdentity identity
  if !(Check.strList identity "allowed_inputs").contains input then
    refuse "F-PLN-CAP-UNASSIGNED" "allowed_inputs" s!"the authority does not accept {input}"
  if !(Check.strList identity "allowed_dispositions").contains disposition then
    refuse "F-PLN-CAP-UNASSIGNED" "allowed_dispositions" s!"the authority may not dispose {disposition}"

/-- A translation witness has a direction, and is used only in it (`[GM-KER-041]`). -/
@[gaimua_req "GM-KER-041"]
def useWitness (w : Json) (requiredDirection : String) : J Unit := do
  check Shapes.translationWitness w
  if w.getStr? "direction" != some requiredDirection then
    refuse "F-STS-E-WITHOUT-SOURCE" "direction" "fidelity is not symmetric; the witness is used only in its direction"

/-- A theorem card and a formal task carry their binders, hypotheses and quantifiers (`[GM-KER-042]`). -/
@[gaimua_req "GM-KER-042"]
def judgeCard (card task : Json) : J Unit := do
  check Shapes.theoremCard card
  check Shapes.formalTask task

/-- A dependency admission carries its world map, scope embedding, relation profile, hypotheses and freshness
(`[GM-STS-008]`). -/
@[gaimua_req "GM-STS-008"]
def judgeAdmission (a : Json) : J Unit := check Shapes.dependencyAdmission a

/-- A retraction names its subject, affected roles, affected scope and reason (`[GM-ART-056]`, `[GM-PRM-029]`). -/
@[gaimua_req "GM-ART-056" "GM-PRM-029"]
def judgeRetraction (r : Json) : J Unit := check Shapes.retractionRecord r

/-- The relation strength of a comparison and the status of the claim are recorded as given: neither is computed
from the other (`[GM-STS-007]`). -/
@[gaimua_req "GM-STS-007"]
def recordComparison (a : Json) : J Json := do
  let s := (a.getStr? "status").getD ""
  let r := (a.getStr? "relation_kind").getD ""
  let _ ← lift (Status.ofWire s)
  if r.isEmpty then refuse "F-STS-TEXT-IDENTITY" "relation_kind" "the relation strength is recorded separately"
  if (a.get? "relation_from_status").isSome || (a.get? "status_from_relation").isSome then
    refuse "F-STS-TEXT-IDENTITY" "relation_kind" "relation strength and status are not derived from each other"
  return .obj [("status", .str s), ("relation_kind", .str r)]

end GaiMua.Provenance
