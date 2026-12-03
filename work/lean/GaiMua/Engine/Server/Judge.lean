import GaiMua.Core.Status.GateJson
import GaiMua.Core.Artifact.Graph
import GaiMua.Core.Authority.Structure
import GaiMua.Core.Math.Cocycle
import GaiMua.Engine.Graph
import GaiMua.Core.Status.Governance
import GaiMua.Core.Authority.Epoch
import GaiMua.Core.Artifact.Provenance

/-!
# The `judge` method of `gaimua-kernel`: routing to the judgments of `GaiMua.Core`

`judge {judgment, …}` names one judgment and supplies its inputs. The router only reads the inputs and calls the
judgment; every decision is made by a function of `GaiMua.Core` (ring R1). Two judgments use the untrusted graph
search of `GaiMua.Engine.Graph` to *find* a certificate, which the Core checker then accepts or refuses. The answer is
one of the six outcomes: `Success` (with a value where the judgment computes one), `Rejection` with the failure
identifier, the offending field and a diagnostic, or `Unknown`. A refusal carries the identity the subject was
submitted under, so that a malformed artifact is refused with its identity preserved (`[GM-ART-072]`).
-/

namespace GaiMua.Judge

open Check

def success : Json := .obj [("tag", .str "Success")]
def value (v : Json) : Json := .obj [("tag", .str "Success"), ("value", v)]
def reject (code field detail : String) : Json :=
  .obj [("tag", .str "Rejection"), ("code", .str code), ("field", .str field), ("detail", .str detail)]

def ofJ (r : Identity.J Unit) : Json :=
  match r with
  | .ok _ => success
  | .error e => reject e.code e.field e.detail

def ofE {α : Type} (r : Except (String × String) α) (f : α → Json) : Json :=
  match r with
  | .ok a => f a
  | .error (c, d) => reject c "" d

def str (p : Json) (k : String) : String := (p.getStr? k).getD ""
def sub (p : Json) (k : String := "subject") : Json := (p.get? k).getD .null
def bool (p : Json) (k : String) : Bool :=
  match p.get? k with
  | some (.bool b) => b
  | _ => false
def strs (p : Json) (k : String) : List String := Check.strList p k
def nat (p : Json) (k : String) : Nat := ((p.getInt? k).getD 0).toNat

def status (p : Json) (k : String) (f : Status → Json) : Json := ofE (Status.ofWire (str p k)) f

def edges (p : Json) (k : String := "edges") : List Graph.Edge :=
  ((p.getArr? k).getD []).filterMap fun
    | .arr [.str a, .str b] => some (a, b)
    | _ => none

def hexBytes (s : String) : ByteArray := (Hex.decode s).getD ByteArray.empty
def hexList (p : Json) (k : String) : List ByteArray := (strs p k).map hexBytes

def readRole (s : String) : Option Structure.Role :=
  [("proposal", Structure.Role.proposal), ("scoped_computation", .scopedComputation),
   ("evidence_governance", .evidenceGovernance), ("external_authority", .externalAuthority),
   ("evolution_contract", .evolutionContract)].lookup s

def readAct (s : String) : Option Structure.Act :=
  [("draft", Structure.Act.draft), ("retrieve", .retrieve), ("propose", .propose), ("elaborate", .elaborate),
   ("request_computation", .requestComputation), ("seal", .seal), ("certify", .certify), ("sign", .sign),
   ("promote", .promote), ("publish", .publish), ("retract", .retract), ("roll_back", .rollBack),
   ("check_property", .checkProperty), ("emit_scoped_result", .emitScopedResult), ("emit_failure", .emitFailure),
   ("change_target", .changeTarget), ("change_status", .changeStatus), ("self_authorise", .selfAuthorise),
   ("validate_records", .validateRecords), ("issue_judgment", .issueJudgment), ("assemble_dossier", .assembleDossier),
   ("rewrite_output", .rewriteOutput), ("infer_judgment", .inferJudgment),
   ("authorise_status_event", .authoriseStatusEvent), ("reject_status_event", .rejectStatusEvent),
   ("authorise_publication", .authorisePublication), ("authorise_retraction", .authoriseRetraction),
   ("erase_history", .eraseHistory), ("settle_unknown", .settleUnknown),
   ("read_approved_telemetry", .readApprovedTelemetry), ("evaluate", .evaluate), ("reward", .reward),
   ("train", .train), ("mutate", .mutate), ("canary", .canary)].lookup s

def readPlane (s : String) : Option Structure.Plane :=
  [("A", Structure.Plane.A), ("B", .B), ("C", .C), ("D", .D), ("E", .E)].lookup s

def readMaterial (s : String) : Option Structure.Material :=
  [("produced", Structure.Material.produced), ("selected", .selected), ("activated", .activated),
   ("failed", .failed)].lookup s

def readAuthAct (s : String) : Option Structure.AuthAct :=
  [("prove", Structure.AuthAct.prove), ("certify", .certify), ("sign", .sign), ("promote", .promote),
   ("roll_back", .rollBack), ("attest_activation", .attestActivation), ("absolve", .absolve)].lookup s

def readSignal (s : String) : Option Structure.Signal :=
  [("observability", Structure.Signal.observability), ("consensus", .consensus), ("confidence", .confidence),
   ("novelty", .novelty), ("utility", .utility), ("vote", .vote), ("score", .score), ("debate", .debate)].lookup s

def closureName : Structure.Closure → String
  | .produceProve => "produce-and-prove"
  | .produceCertify => "produce-and-certify"
  | .selectPromote => "select-and-promote"
  | .activateAttest => "activate-and-attest"
  | .failAbsolve => "fail-and-absolve"

def unknownInput (what : String) : Json := reject "F-KER-OP-NOT-PERMITTED" what s!"unknown {what}"

def flux (j : Json) : Cocycle.Flux :=
  ⟨(j.getInt? "num").getD 0, ((j.getInt? "den").getD 1).toNat, str j "unit", j.getStr? "orientation", str j "notion"⟩

def cover (p : Json) : Cocycle.Cover :=
  ((p.getArr? "cover").getD []).filterMap fun c =>
    match c.getInt? "from", c.getInt? "to", c.getArr? "images" with
    | some a, some b, some xs => some ((a.toNat, b.toNat), xs.filterMap fun
        | .int i => some i.toNat
        | _ => none)
    | _, _, _ => none

def verdictJson : Cocycle.Verdict → Json
  | .compatible => value (.obj [("verdict", .str "Compatible")])
  | .incompatibleWithinProfile f x a b => value (.obj [("verdict", .str "IncompatibleWithinProfile"),
      ("face", .arr [.int f.i, .int f.j, .int f.k]), ("counterexample", .obj [("normal_form", .int x),
      ("via_j", .int a), ("direct", .int b)]), ("ledger", .str "OBSTRUCTED")])
  | .incomplete f m => value (.obj [("verdict", .str "Incomplete"), ("face", .arr [.int f.i, .int f.j, .int f.k]),
      ("missing", .str m), ("ledger", .str "INCOMPLETE")])

def typedVerdictJson : Cocycle.TypedVerdict → Json
  | .compatible => value (.obj [("verdict", .str "Compatible")])
  | .incompatible (an, ad) (bn, bd) => value (.obj [("verdict", .str "Incompatible"),
      ("a", .arr [.int an, .int ad]), ("b", .arr [.int bn, .int bd])])
  | .illTyped w => value (.obj [("verdict", .str "IllTypedComparison"), ("missing", .str w)])

def machine? (name : String) : Option Identity.Machine := Identity.machines.find? (·.name == name)

/-- The router. -/
def route (p : Json) : Json :=
  match str p "judgment" with
  -- Part I
  | "status" => status p "code" fun s => value (.str s.toWire)
  | "gate" => GateJson.decideJson (sub p "policy") (sub p "request") (sub p "evidence")
  | "role_act" =>
    match readRole (str p "role"), readAct (str p "act") with
    | some r, some a => ofE (Structure.act r a) fun _ => success
    | none, _ => unknownInput "role"
    | _, none => unknownInput "act"
  | "register_roles" =>
    let rs := (strs p "roles").filterMap readRole
    if rs.length != (strs p "roles").length then unknownInput "role"
    else ofE (Structure.registerRoles rs) fun _ => success
  | "register_root" =>
    let existing := ((p.getArr? "existing").getD []).filterMap fun e =>
      match e.getStr? "principal", e.getInt? "ordinal" with
      | some a, some o => some (a, o.toNat)
      | _, _ => none
    ofE (Structure.registerRoot existing (str p "principal") (nat p "ordinal")) fun _ => success
  | "root_judgment" =>
    match Structure.roots.find? (·.ordinal == nat p "ordinal") with
    | some r =>
      if (repr r.judgment).pretty == str p "requested" then success
      else reject "F-ROT-MUTATION-IN-EPOCH" "judgment" s!"root {r.ordinal} ({r.canonicalRole}) may not {str p "requested"}"
    | none => unknownInput "root"
  | "crossing" =>
    match readPlane (str p "src"), readPlane (str p "dst") with
    | some s, some d =>
      match Structure.crossing s d (bool p "certified") (bool p "fidelity") (bool p "broadens") with
      | none => success
      | some c =>
        let code := match c with
          | .bToD => "F-PLN-B-TO-D"
          | .cToDWithoutA => "F-PLN-C-WITHOUT-A"
          | .eBroadening => "F-PLN-E-BROADENING"
        .obj [("tag", .str "Rejection"), ("code", .str code), ("field", .str "attempted_crossing"),
          ("detail", .str s!"PlaneCrossingRefusal: {c.wire}"), ("attempted_crossing", .str c.wire)]
    | _, _ => unknownInput "plane"
  | "self_act" =>
    match readMaterial (str p "material"), readAuthAct (str p "act") with
    | some m, some a =>
      match Structure.selfAct m a with
      | none => success
      | some (cl, code) =>
        .obj [("tag", .str "Rejection"), ("code", .str code), ("field", .str "material_role"),
          ("detail", .str s!"{str p "material"} may not {str p "act"}"),
          ("closure", match cl with | some c => .str (closureName c) | none => .null)]
    | _, _ => unknownInput "material role or act"
  | "independence" =>
    let dims := match p.get? "dimensions" with
      | some (.obj kvs) => kvs.filterMap fun
          | (k, .str v) => some (k, v)
          | _ => none
      | _ => []
    ofE (Structure.independence (str p "producer") (str p "checker") (str p "attested_by") dims) fun _ => success
  | "flow" =>
    let steps := ((p.getArr? "steps").getD []).map fun s => (str s "kind", str s "actor")
    ofE (Structure.checkFlow steps) fun _ => success
  | "signal" =>
    match readSignal (str p "signal") with
    | some s => reject (Structure.signalRefusal s) "ground" s!"{str p "signal"} carries no semantic authority"
    | none => unknownInput "signal"
  | "task" => ofJ (World.compileTask (sub p) (strs p "admitted_worlds") (strs p "requested_operations"))
  | "obstruction" => ofJ (World.judgeObstruction (sub p))
  | "status_assertion" => ofJ (Evidence.judgeStatusAssertion (sub p))
  | "claim_key" => value (.str (Evidence.claimKey (sub p)))
  | "e_grounds" => ofJ (Evidence.groundsForE (str p "ground"))
  | "heuristic" => status p "status" fun s => ofJ (Evidence.admitHeuristic s)
  | "record_as" => ofJ (Evidence.recordAs (str p "outcome") (str p "reading"))
  | "abstention" => ofJ (Evidence.judgeAbstention (sub p))
  | "uncertainty" => ofJ (Evidence.judgeUncertainty (sub p) (bool p "in_support"))
  | "typed_failure" => ofJ (Evidence.judgeTypedFailure (sub p))
  | "architecture_failure" => ofJ (Evidence.judgeArchitectureFailure (sub p))
  | "failure_bundle" => ofJ (Evidence.judgeFailureBundle (sub p))
  | "selective_evaluation" => ofJ (Evidence.judgeSelectiveEvaluation (sub p))
  | "act_on_artifact" => ofJ (Evidence.actOnArtifact (str p "kind") (str p "act"))
  | "ledger" =>
    value (.obj ((Evidence.ledger (strs p "classes") (strs p "outcomes")).map fun (c, n) => (c, .int n)))
  -- Part III
  | "envelope" => ofJ (Identity.judgeEnvelope (sub p) (bool p "intake"))
  | "envelope_ids" =>
    let e := sub p
    value (.obj [("payload_id", .str (Identity.payloadId (str e "artifact_type") (str e "schema_version")
        ((e.get? "payload").getD .null))), ("record_id", .str (Identity.recordId e))])
  | "binding" => ofJ (Identity.validateBinding (sub p) (str p "class") (sub p "registration"))
  | "binding_digest" =>
    value (.str (Identity.bindingDigest (Identity.domainFor (str p "class")) (str p "epoch")
      ((p.getArr? "entries").getD [])))
  | "transition" =>
    match machine? (str p "machine") with
    | some m => ofJ (Identity.transition m (str p "from") (str p "to"))
    | none => unknownInput "lifecycle"
  | "receipt_history" => ofJ (Identity.receiptHistory (strs p "states"))
  | "world" => ofJ (World.judgeWorld (sub p))
  | "world_succession" => ofJ (World.judgeWorldSuccession (sub p "old") (sub p "new"))
  | "height" => ofJ (World.applyAtHeight (str p "established") (str p "world"))
  | "candidate_world" => ofJ (World.judgeCandidateWorld (sub p))
  | "promote_candidate" =>
    status p "ceiling" fun c => status p "target" fun t => ofJ (World.promoteCandidate c t)
  | "admit_candidate" => ofJ (World.admitCandidate (sub p) (strs p "passed"))
  | "identity_transport" => ofJ (World.transportIdentity (str p "policy") (bool p "witness"))
  | "map" => ofJ (World.judgeMap (sub p))
  | "equivalence" => ofJ (World.judgeEquivalence (sub p))
  | "profile" => ofJ (World.judgeProfile (sub p))
  | "transport" =>
    status p "source_status" fun s =>
      ofJ (World.judgeTransport (sub p "map") (sub p "profile") (sub p "receipt") s (str p "source_strength"))
  | "bridge" => ofJ (World.judgeBridge (sub p))
  | "assumption_closure" => ofJ (World.judgeClosure (sub p))
  | "apply_under" => ofJ (World.applyUnder (strs p "result_hypotheses") (strs p "application_hypotheses"))
  | "scope" => ofJ (World.judgeScope (sub p) (str p "evidence_kind"))
  | "conclude" => ofJ (World.conclude (str p "certified") (str p "requested") (bool p "finite_domain"))
  | "support" => ofJ (World.judgeSupport (sub p))
  | "source_binding" => ofJ (Evidence.judgeSourceBinding (sub p))
  | "receipt" => ofJ (Evidence.judgeReceipt (sub p))
  | "certificate" => ofJ (Evidence.judgeCertificate (sub p))
  | "environment" => ofJ (Evidence.judgeEnvironment (sub p))
  | "axiom_closure" => ofJ (Evidence.judgeAxiomClosure (sub p))
  | "replay" => ofJ (Evidence.judgeReplay (sub p "manifest") (sub p "judgment_record"))
  | "receipt_use" => ofJ (Evidence.judgeReceiptUse (sub p))
  | "issue_receipt" => ofJ (Evidence.issueReceipt (sub p "fidelity") (sub p "replay") (sub p "axiom_closure"))
  | "evidence_bundle" => ofJ (Evidence.judgeEvidenceBundle (sub p) (bool p "as_establishing"))
  | "freshness" => ofJ (Evidence.judgeFreshness (sub p) (bool p "self_asserted"))
  | "manifest" => ofJ (Graph.judgeManifest (sub p))
  | "delta" => ofJ (Graph.judgeDelta (sub p))
  | "resolve_conflict" => ofJ (Graph.resolveConflict (p.getStr? "judgment_ref"))
  | "depend_on" => ofJ (Graph.dependOn (str p "key") (strs p "quarantined"))
  | "dependency_closure" => ofJ (Graph.judgeDependencyClosure (sub p) (bool p "claimed_complete"))
  | "snapshot_citation" => ofJ (Graph.judgeSnapshotCitation (sub p))
  | "contradiction" => ofJ (Graph.judgeContradiction (sub p))
  | "result_state" => value (.str (Graph.resultState (bool p "revoked") (bool p "superseded")))
  | "authority_graph" =>
    let es := edges p
    let order := Engine.Graph.topoOrder es
    let cyc := if order.isNone then Engine.Graph.findCycle es else none
    match Graph.judgeAuthorityGraph es order cyc with
    | .ok _ => value (.obj [("order", .arr ((order.getD []).map Json.str))])
    | .error e => .obj [("tag", .str "Rejection"), ("code", .str e.code), ("field", .str e.field),
        ("detail", .str e.detail), ("cycle", .arr ((cyc.getD []).map Json.str))]
  | "stale" =>
    let es := edges p
    if ((p.getArr? "edges").getD []).length != es.length || es.any (fun (a, b) => a.isEmpty || b.isEmpty) then
      reject "F-ALG-DOMAIN-BREACHED" "edges" "every recorded dependency is a pair of non-empty artifact identifiers"
    else
    let seeds := strs p "seeds"
    let proposed := match p.get? "proposed" with
      | some (.arr xs) => some (xs.filterMap fun
          | Json.str s => some s
          | _ => none)
      | _ => none
    let s := proposed.getD (Engine.Graph.staleSet es seeds)
    match Graph.judgeStale es seeds s with
    | .ok _ => value (.obj [("stale", .arr (s.map Json.str))])
    | .error e => reject e.code e.field e.detail
  | "merkle_inclusion" =>
    if Graph.verifyInclusion (hexBytes (str p "leaf_hex")) (nat p "index") (nat p "size") (hexList p "path")
        (hexBytes (str p "root")) then value (.obj [("inclusion", .bool true)])
    else reject "F-REG-MERKLE-AS-VALIDATION" "path" "the inclusion proof does not verify against the root"
  | "merkle_consistency" =>
    if Graph.verifyConsistency (nat p "first") (nat p "second") (hexBytes (str p "first_root"))
        (hexBytes (str p "second_root")) (hexList p "proof") then value (.obj [("consistent", .bool true)])
    else reject "F-REG-MERKLE-AS-VALIDATION" "proof" "the consistency proof does not verify"
  | "merkle_reading" => ofJ (Graph.readMerkle (bool p "as_validation"))
  | "shape" =>
    match Shapes.find? (str p "shape") with
    | some sh => ofJ (check sh (sub p))
    | none => unknownInput "shape"
  -- campaign K1
  | "k1_face" =>
    match p.getArr? "face" with
    | some [.int i, .int j, .int k] =>
      verdictJson (Cocycle.checkFace (cover p) (nat p "normal_forms") ⟨i.toNat, j.toNat, k.toNat⟩)
    | _ => unknownInput "face"
  | "k1_flux" =>
    typedVerdictJson (Cocycle.typedCompare (flux (sub p "a")) (flux (sub p "b")) (str p "restriction_variance")
      (str p "pushforward_variance"))
  -- governance, epochs, provenance
  | "status_history" => ofJ (Governance.statusHistory (strs p "states"))
  | "eligibility" => value (.str (Governance.eligibility (bool p "assessable") (bool p "eligible")))
  | "publish" => ofJ (Governance.publish (bool p "manifest_sealed") (str p "sealed_digest") (str p "authorised_digest")
      (str p "published_digest"))
  | "governed_state" => ofJ (Governance.judgeGovernedState (sub p))
  | "chain_step" =>
    match str p "link" with
    | "validity" => ofJ (Governance.chainStep .validity (str p "ground"))
    | "promotion" => ofJ (Governance.chainStep .promotion (str p "ground"))
    | "publication" => ofJ (Governance.chainStep .publication (str p "ground"))
    | _ => unknownInput "link"
  | "promotion_replay_history" => ofJ (Governance.promotionReplayHistory (strs p "states"))
  | "mutate_root" => ofJ (Epoch.mutateRoot (str p "aspect") (str p "path"))
  | "activate_epoch" => ofJ (Epoch.activateEpoch (sub p "successor") (sub p "readiness") (strs p "steps")
      (strs p "executed_plans"))
  | "status_under_epoch" => value (.str (Epoch.statusUnderEpoch (str p "established") (str p "current")
      (strs p "covered") (str p "result")))
  | "epoch_artifact" => ofJ (Epoch.judgeEpochArtifact (sub p))
  | "binding_failure" => ofJ (Epoch.judgeBindingFailure (sub p))
  | "report_binding_failure" =>
    match Epoch.reportBindingFailure (str p "code") (str p "alias") with
    | .ok v => value v
    | .error e => reject e.code e.field e.detail
  | "derive_decision" => ofJ (Epoch.deriveDecision (str p "artifact_type"))
  | "generator_output" => ofJ (Epoch.judgeGeneratorOutput (str p "artifact_type"))
  | "evaluation_report" => ofJ (Epoch.judgeEvaluationReport (sub p) (str p "independence_basis"))
  | "passport" =>
    let st := ((p.getArr? "store").getD []).filterMap fun e =>
      match e.getStr? "ref", e.get? "passport" with
      | some r, some v => some (r, v)
      | _, _ => none
    match Epoch.resolvePassport (str p "ref") st with
    | .ok v => value v
    | .error e => reject e.code e.field e.detail
  | "state" => ofJ (Epoch.judgeState (sub p))
  | "observation" => ofJ (Epoch.judgeObservation (sub p))
  | "resolve_citation" =>
    match Provenance.resolveCitation (sub p) with
    | .ok v => value v
    | .error e => reject e.code e.field e.detail
  | "acceptance_holds" => value (.bool (Provenance.acceptanceHolds (str p "accepted") (str p "current")))
  | "link_provenance" => ofJ (Provenance.linkProvenance (sub p) ((p.getArr? "existing").getD []) (bool p "as_evidence"))
  | "antecedence" =>
    let refs := ((p.getArr? "refs").getD []).filterMap fun r =>
      match r.getStr? "ref", r.getInt? "seq" with
      | some a, some s => some (a, s.toNat)
      | _, _ => none
    ofJ (Provenance.judgeAntecedence (nat p "issued_at") refs)
  | "amend_issued" => ofJ (Provenance.amendIssued (str p "receipt"))
  | "classify" => ofJ (Provenance.classify (str p "kind") (str p "constructor"))
  | "migration" => ofJ (Provenance.judgeMigration (sub p))
  | "discharge" => ofJ (Provenance.dischargeObligation (str p "evidence_kind"))
  | "authority_act" => ofJ (Provenance.authorityAct (sub p) (str p "input") (str p "disposition"))
  | "use_witness" => ofJ (Provenance.useWitness (sub p) (str p "required_direction"))
  | "card" => ofJ (Provenance.judgeCard (sub p "card") (sub p "task"))
  | "admission" => ofJ (Provenance.judgeAdmission (sub p))
  | "retraction" => ofJ (Provenance.judgeRetraction (sub p))
  | "record_comparison" =>
    match Provenance.recordComparison (sub p) with
    | .ok v => value v
    | .error e => reject e.code e.field e.detail
  | other => reject "F-KER-OP-NOT-PERMITTED" "judgment" s!"there is no judgment '{other}'"

/-- The names the router accepts, for `info`. -/
def judgments : List String :=
  ["status", "gate", "role_act", "register_roles", "register_root", "root_judgment", "crossing", "self_act",
   "independence", "flow", "signal", "task", "obstruction", "status_assertion", "claim_key", "e_grounds",
   "heuristic", "record_as", "abstention", "uncertainty", "typed_failure", "architecture_failure", "failure_bundle",
   "selective_evaluation", "act_on_artifact", "ledger", "envelope", "envelope_ids", "binding", "binding_digest",
   "transition", "receipt_history", "world", "world_succession", "height", "candidate_world", "promote_candidate",
   "admit_candidate", "identity_transport", "map", "equivalence", "profile", "transport", "bridge",
   "assumption_closure", "apply_under", "scope", "conclude", "support", "source_binding", "receipt", "certificate",
   "environment", "axiom_closure", "replay", "receipt_use", "issue_receipt", "evidence_bundle", "freshness",
   "manifest", "delta", "resolve_conflict", "depend_on", "dependency_closure", "snapshot_citation", "contradiction",
   "result_state", "authority_graph", "stale", "merkle_inclusion", "merkle_consistency", "merkle_reading", "shape",
   "k1_face", "k1_flux", "status_history", "eligibility", "publish", "governed_state", "chain_step",
   "promotion_replay_history", "mutate_root", "activate_epoch", "status_under_epoch", "epoch_artifact",
   "binding_failure", "report_binding_failure", "derive_decision", "generator_output", "evaluation_report", "passport",
   "state", "observation", "resolve_citation", "acceptance_holds", "link_provenance", "antecedence", "amend_issued",
   "classify", "migration", "discharge", "authority_act", "use_witness", "card", "admission", "retraction",
   "record_comparison"]

/-- Attach the identity the subject was submitted under to a refusal (`[GM-ART-072]`). -/
def withSubmittedIdentity (p : Json) (out : Json) : Json :=
  match out, (sub p).getStr? "record_id" with
  | .obj kvs, some rid =>
    match kvs.lookup "tag" with
    | some (Json.str "Rejection") => .obj (kvs ++ [("submitted_identity", Json.str rid)])
    | _ => out
  | _, _ => out

end GaiMua.Judge
