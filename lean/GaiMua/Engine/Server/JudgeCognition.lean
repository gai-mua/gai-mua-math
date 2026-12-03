import GaiMua.Engine.Server.JudgeReview
import GaiMua.Core.Language.Cognition
import GaiMua.Core.Gdra.Campaign

/-!
# The `judge` method for GCA and GDRA (Chapters 52 and 53)

* `gca_*` — Chapter 52 (`GaiMua.Language.Cognition`); `gca_reflect` runs a sequence of reflection proposals through
  the lineage state machine and returns each disposition.
* `gdr_*` — the clauses of Chapter 53 beyond M2 (`GaiMua.Gdra.Campaign`); `gdr_manifest` derives the required faces
  from the cover policy and `gdr_closure` decides closure against them.
-/

namespace GaiMua.JudgeCognition

open Judge JudgeUniverse JudgeTre

open Language.Cognition in
def contractOf (j : Json) : Contract :=
  ⟨strsOf ((j.get? "permissions").getD .null), strsOf ((j.get? "scope").getD .null),
    strsOf ((j.get? "capabilities").getD .null), natOf j "budget"⟩

open Language.Cognition in
def dispositionJ : Disposition → Json
  | .admitSameLineage => .str "admit-same-lineage"
  | .deny why => .str s!"deny: {why}"
  | .requireSuccessor => .str "require-successor"
  | .terminateLineage => .str "terminate-lineage"
  | .existingTerminal => .str "existing-terminal"

open Language.Cognition in
def proposalOf? (j : Json) : Option Proposal := do
  pure ⟨← Delta.ofTag? (str j "delta"), boolOf j "counterevidence_complete", natOf j "cost", str j "author",
    str j "reviewer", boolOf j "terminate"⟩

open Language.Cognition in
def reflect (p : Json) : Json :=
  match ((p.getArr? "proposals").getD []).mapM proposalOf? with
  | none => reject "F-GCA-REFLECTION-UNTYPED" "proposals" "each proposal is classified by its target delta"
  | some ps =>
    let (ds, final) := ps.foldl (fun (acc : List Json × Lineage) q =>
      let (d, l') := step acc.2 q
      (acc.1 ++ [dispositionJ d], l')) ([], Lineage.open_ 0 (natOf p "budget"))
    .obj [("tag", .str "Success"), ("value", .obj [("dispositions", .arr ds), ("final", .str (match final with
      | .open_ n b => s!"open: {n} steps, budget {b}"
      | .terminal r => s!"terminal: {r}"))])]

open Language.Cognition in
def route52? (p : Json) : Option Json :=
  match str p "judgment" with
  | "gca_resolve" => some (ofJ (resolveInput (pairsOf ((p.get? "bound").getD .null) "field" "ref") (str p "basis")))
  | "gca_mark" => some (ofJ (markOwn (str p "mark")))
  | "gca_failure" => some (ofJ (reportFailure (str p "kind") (str p "reported")))
  | "gca_change" => some (ofJ (changeCommitted (boolOf p "in_place") (str p "predecessor") (strs p "named")))
  | "gca_state" => some (ofJ (reportState (str p "state") (str p "as")))
  | "gca_permits" => some (ofJ (permits (((p.getArr? "contracts").getD []).map contractOf) (str p "operation")
      (natOf p "cost")))
  | "gca_admit" => some (match admitContract (strs p "passed") (str p "response") with
    | .ok r => .obj [("tag", .str "Success"), ("value", .obj [("disposition", .str r)])]
    | .error e => reject e.code e.field e.detail)
  | "gca_same_context" => some (match sameContext (sub p "left") (sub p "right") (str p "basis") with
    | .ok b => .obj [("tag", .str "Success"), ("value", .obj [("same", .bool b)])]
    | .error e => reject e.code e.field e.detail)
  | "gca_absence" => some (ofJ (inferAbsence (boolOf p "from_view") (boolOf p "authorised_closure")))
  | "gca_extend" => some (match statusOf? (str p "predecessor"), statusOf? (str p "new") with
    | some a, some b => ofJ (extendResult a b)
    | _, _ => reject "F-GCA-DIRECTION-REVERSED" "status" "the statuses are status codes")
  | "gca_restrict" => some (ofJ (restrictEffect (str p "effect")))
  | "gca_conflict" => some (ofJ (resolveConflict (boolOf p "conflicting") (str p "resolution")))
  | "gca_coordinates" => some (ofJ (checkCoordinates (pairsOf ((p.get? "coordinates").getD .null) "coordinate" "value")
      (boolOf p "scalar")))
  | "gca_coverage" => some (ofJ (coverage (str p "predicate") (str p "witness") (listOpt p "uncovered") (boolOf p "bounded")
      (str p "claim")))
  | "gca_topology" => some (ofJ (topologyTerm (str p "ambient_category") (str p "coverage_data") (strs p "obligations")
      (str p "term")))
  | "gca_hypercover" => some (ofJ (callHypercover (strs p "fields")))
  | "gca_restriction" => some (ofJ (restriction (str p "spec") (str p "loss_profile") (boolOf p "synthesised_from_map")
      (boolOf p "inverted_without_map")))
  | "gca_readiness" => some (ofJ (readReadiness (str p "reading")))
  | "gca_compatibility" => some (ofJ (compatibilityConclusion (str p "strength") (str p "scope") (str p "claim")))
  | "gca_overlap" => some (ofJ (overlap (str p "declared") (str p "used") (str p "comparison_theorem")
      (boolOf p "typed_construction")))
  | "gca_vacuity" => some (ofJ (vacuity (str p "basis")))
  | "gca_local_validation" => some (ofJ (localValidation (str p "worker") (str p "validator") (boolOf p "status_effect")))
  | "gca_refinement" => some (ofJ (refinement (str p "predecessor") (strs p "inherited_failures") (strs p "cited")
      (str p "discharges_with")))
  | "gca_reflect" => some (reflect p)
  | "gca_continue" => some (match ((p.getArr? "proposals").getD []).mapM proposalOf? with
    | none => reject "F-GCA-REFLECTION-LAUNDERED" "proposals" "each proposal is classified by its target delta"
    | some ps =>
      let start : Lineage := if boolOf p "terminal" then .terminal "terminated" else .open_ 0 (natOf p "budget")
      match ps.foldlM continueLineage start with
      | .ok _ => success
      | .error e => reject e.code e.field e.detail)
  | "gca_universe" => some (ofJ (checkUniverseProfile (strs p "declared") (str p "universes_by")))
  | "gca_enlargement" => some (ofJ (enlargement (str p "inclusion") (str p "shapes_inclusion") (strs p "preserved_closure")
      (str p "inferred")))
  | "gca_smallness" => some (ofJ (smallness (str p "profile") (str p "kind") (str p "used")))
  | "gca_completeness" => some (ofJ (completeness (str p "indexing_profile") (boolOf p "across_shift") (boolOf p "requalified")))
  | "gca_shift" => some (ofJ (shift (str p "world_ref") (str p "profile_ref") (boolOf p "identify_worlds_by_profile")))
  | "gca_planes" => some (ofJ (composePlanes (((p.getArr? "edges").getD []).map fun e => (str e "plane",
      boolOf e "indispensable")) (str p "composed_plane")))
  | "gca_validator" => some (ofJ (validatorAct (str p "validator") (str p "mandate") (str p "act") (boolOf p "confers_status")))
  | "gca_firewall" => some (ofJ (firewallRefusal (str p "crossing") (p.getStr? "weaker_relation") (boolOf p "preserved")
      (boolOf p "read_as_refutation")))
  | "gca_quarantine" => some (ofJ (quarantine (strs p "blocked") (boolOf p "read_as_false")))
  | _ => none

open Gdra.Campaign in
def facesOf (j : Json) : List (List String) := match j with
  | .arr xs => xs.map strsOf
  | _ => []

open Gdra.Campaign in
def route53? (p : Json) : Option Json :=
  match str p "judgment" with
  | "gdr_signal" => some (match recordSignal (str p "signal") (boolOf p "used_to_discharge") with
    | .ok r => .obj [("tag", .str "Success"), ("value", .obj [("recorded_as", .str r)])]
    | .error e => reject e.code e.field e.detail)
  | "gdr_memory" => some (ofJ (memoryClaim (boolOf p "restrictions_checked") (boolOf p "compatibility_checked")
      (boolOf p "law_checked")))
  | "gdr_workflow" => some (ofJ (workflowAs (str p "reading")))
  | "gdr_coverage" => some (ofJ (coverageFrom (str p "basis")))
  | "gdr_capability" => some (ofJ (workerCapability (strs p "granted") (str p "used") (str p "source")))
  | "gdr_section_receipt" => some (ofJ (sectionReceipt (str p "producer") (str p "issuer") (boolOf p "same_record")))
  | "gdr_stale" => some (ofJ (markStale (strs p "predicate") (strs p "current") (str p "basis")))
  | "gdr_accept_receipt" => some (ofJ (acceptReceipt (str p "receipt_cover") (str p "receipt_section")
      (str p "artifact_cover") (str p "artifact_section")))
  | "gdr_manifest" => some (let m := manifest (str p "policy") (strs p "members")
      .obj [("tag", .str "Success"), ("value", .obj [("faces", .arr (m.map fun f => .arr (f.map .str)))])])
  | "gdr_check_manifest" => some (ofJ (checkManifest (str p "policy") (strs p "members")
      (facesOf ((p.get? "claimed").getD .null)) (str p "basis")))
  | "gdr_closure" => some (match closure (manifest (str p "policy") (strs p "members")) (facesOf ((p.get? "present").getD .null))
      (boolOf p "residue_permitted") (boolOf p "as_proportion") with
    | .ok .closed => .obj [("tag", .str "Success"), ("value", .obj [("closure", .str "closed")])]
    | .ok (.partial_ r) => .obj [("tag", .str "Success"), ("value", .obj [("closure", .str "partial"),
        ("residue", .arr (r.map fun f => .arr (f.map .str)))])]
    | .error e => reject e.code e.field e.detail)
  | "gdr_compare" => some (ofJ (compareNumeric (p.getStr? "unit_left") (p.getStr? "unit_right")))
  | "gdr_repair" => some (ofJ (repair (str p "subject_digest") (str p "successor") (boolOf p "edits_campaign")))
  | "gdr_chain" => some (ofJ (checkChain (((p.getArr? "chain").getD []).map fun c => (str c "state", natOf c "measure"))
      (str p "basis")))
  | "gdr_successor" => some (ofJ (successorRun (strs p "changed") (boolOf p "reauthorised") (boolOf p "compensation_erases")))
  | "gdr_bundle" => some (ofJ (checkBundle (pairsOf ((p.get? "fields").getD .null) "field" "value") (str p "presented_as")))
  | "gdr_residuals" => some (ofJ (residualSet (listOpt p "residuals") (str p "computation_receipt")))
  | "gdr_requirements" => some (ofJ (requirementSet (str p "sealed_by") (str p "assembler")
      (boolOf p "sealed_before_verification")))
  | "gdr_certification" => some (match readCertificationReceipt (boolOf p "revocable") (boolOf p "replay_sensitive")
      (strs p "requirements") (str p "epoch") (str p "as") (boolOf p "checker_revoked") with
    | .ok r => .obj [("tag", .str "Success"), ("value", .obj [("receipt", .str r)])]
    | .error e => reject e.code e.field e.detail)
  | _ => none

def judgments : List String :=
  ["gca_resolve", "gca_mark", "gca_failure", "gca_change", "gca_state", "gca_permits", "gca_admit", "gca_same_context",
   "gca_absence", "gca_extend", "gca_restrict", "gca_conflict", "gca_coordinates", "gca_coverage", "gca_topology",
   "gca_hypercover", "gca_restriction", "gca_readiness", "gca_compatibility", "gca_overlap", "gca_vacuity",
   "gca_local_validation", "gca_refinement", "gca_reflect", "gca_continue", "gca_universe", "gca_enlargement", "gca_smallness",
   "gca_completeness", "gca_shift", "gca_planes", "gca_validator", "gca_firewall", "gca_quarantine", "gdr_signal",
   "gdr_memory", "gdr_workflow", "gdr_coverage", "gdr_capability", "gdr_section_receipt", "gdr_stale",
   "gdr_accept_receipt", "gdr_manifest", "gdr_check_manifest", "gdr_closure", "gdr_compare", "gdr_repair", "gdr_chain",
   "gdr_successor", "gdr_bundle", "gdr_residuals", "gdr_requirements", "gdr_certification"]

def routeAll (p : Json) (kernelHash : String) (authorities : List String) : Json :=
  ((route52? p).orElse fun _ => route53? p).getD (JudgeReview.routeAll p kernelHash authorities)

end GaiMua.JudgeCognition
