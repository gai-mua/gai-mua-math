import GaiMua.Engine.Server.JudgeK0
import GaiMua.Core.Language.Aurora

/-!
# The `judge` method for AURORA and the identity ladder (Chapter 54)

* `aur_*` — the clauses of Chapter 54 (`GaiMua.Language.Aurora`). `aur_identity` checks an identity request and judges
  it from its witness coordinates (`judgeIdentity`, sound by `judgeIdentity_sound`), returning either the judgment —
  its rung, carrier coordinates, consumer and licensed eliminations — or a refusal naming the rung, the missing
  coordinate and the closing evidence; `aur_use` applies a judgment for a consumer.
-/

namespace GaiMua.JudgeAurora

open Judge JudgeUniverse JudgeTre Language.Aurora

def coordsOf (j : Json) : List (String × String) := match j with
  | .obj kvs => kvs.filterMap fun (k, v) => match v with | .str s => some (k, s) | _ => none
  | _ => []

def sealedOf? (j : Json) : Option Sealed := do
  let d ← match str j "disposition" with
    | "accept" => match strs j "trace" with
      | f :: r => some (Disposition.accept f r (strs j "obligations"))
      | [] => none
    | "reject" => some (.reject (str j "failed_premise"))
    | "unknown" => some (.unknown .checkerIncompleteness)
    | _ => none
  pure ⟨str j "edition", d, strs j "obligations", none, natOf j "ceiling", .none⟩

def dispositionTag : Disposition → String
  | .accept .. => "accept"
  | .reject _ => "reject"
  | .unknown _ => "unknown"

def historyOf? (j : Json) : Option History :=
  match str j "kind" with
  | "observation" => some (.observation (strs j "events"))
  | "authority" => some (.authority (strs j "events"))
  | "payload" => some (.payload (strs j "events"))
  | _ => none

def ledgerOf (j : Json) : LossLedger :=
  let triples (k : String) : List (String × String × String) :=
    ((j.getArr? k).getD []).map fun t => (str t "dimension", str t "ref", str t "locator")
  ⟨strs j "retained", strs j "lost", strs j "unknown", triples "recoverable", triples "prohibited",
    ((j.getArr? "weakened").getD []).filterMap fun x => match x with | .int i => some i.toNat | _ => none,
    strs j "omitted", strs j "obligations", strs j "forbidden"⟩

def parseOf (j : Json) : ParseOutcome :=
  match str j "kind" with
  | "ambiguous" => .ambiguous (pairsOf ((j.get? "candidates").getD .null) "tree" "span") (strs j "obligations")
  | "unique" => .unique (str j "tree")
  | _ => .failed (str j "span")

def ofJs {α : Type} (r : Identity.J α) (f : α → Json) : Json :=
  match r with
  | .ok a => f a
  | .error e => reject e.code e.field e.detail

def identity (p : Json) : Json :=
  let rungs := ((p.getArr? "requested_rank").getD []).filterMap fun x => match x with | .int i => some i.toNat | _ => none
  ofJs (checkRequest rungs (str p "consumer") (strs p "eliminations")) fun rq =>
  match judgeIdentity rq (coordsOf (sub p "witness")) with
  | .ok j => value (.obj [("rank", .str j.rung.tag), ("consumer", .str j.consumer),
      ("permitted_eliminations", .arr (j.permitted.map (Json.str ·.name))),
      ("witness", .obj (j.rung.coordinates.filterMap fun k => (lookupCoord (coordsOf (sub p "witness")) k).map
        fun v => (k, .str v))),
      ("proof_status", .str "none"), ("decided_by", .str "GaiMua.Language.Aurora.judgeIdentity_sound (ring R1)")])
  | .error r => .obj [("tag", .str "Rejection"), ("code", .str "F-AUR-REFUSAL-AS-INEQUALITY"),
      ("field", .str r.missing),
      ("detail", .str s!"{r.rung.tag} not obtained: the witness lacks {r.missing}; closing evidence: {r.closing}"),
      ("refusal", .obj [("requested_rank", .str r.rung.tag), ("missing_coordinate", .str r.missing),
        ("closing_evidence", .str r.closing), ("establishes_inequality", .bool false)])]

def use (p : Json) : Json :=
  let rungs := ((p.getArr? "requested_rank").getD []).filterMap fun x => match x with | .int i => some i.toNat | _ => none
  ofJs (checkRequest rungs (str p "issued_for") (strs p "eliminations")) fun rq =>
  match judgeIdentity rq (coordsOf (sub p "witness")) with
  | .ok j => ofJ (useJudgment j (str p "consumer") (strs p "delegation"))
  | .error _ => unknownInput "judgment"

def route54? (p : Json) : Option Json :=
  match str p "judgment" with
  | "aur_status" => some (ofJs (readStatus (p.getStr? "proof_status") ((listOpt p "enumeration").getD ["none"]))
      fun _ => value (.obj [("proof_status", .str "none")]))
  | "aur_artefact" => some (ofJs (recordArtefact (str p "kind") (str p "claimed")) fun e =>
      value (.obj [("establishes", .str e)]))
  | "aur_combine" => some (ofJ (claimFromComponents (((p.getArr? "authorities").getD []).filterMap fun x => match x with
      | .int i => some i.toNat | _ => none) (boolOf p "principal_checked")))
  | "aur_read" => some (ofJ (actOnReading (str p "source") (str p "effect")))
  | "aur_scope" => some (ofJ (selectScope (if str p "stage" == "source_closed" then .sourceClosed else .received)
      (str p "edition") (boolOf p "generated_provenance") (str p "effect")))
  | "aur_parse" => some (ofJ (resolveParse (parseOf (sub p "parse")) (p.getStr? "selected") (str p "reported_as")))
  | "aur_correct" => some (ofJ (correct (boolOf p "in_place") (str p "predecessor") (str p "reason")))
  | "aur_edition" => some (ofJ (useAcrossEditions (str p "sealed_edition") (str p "current_edition")
      (((p.get? "transport").map coordsOf).getD [] |>.map fun (k, v) => (k, [v]))))
  | "aur_compose" => some (match sealedOf? (sub p "left"), sealedOf? (sub p "right") with
    | some a, some b => ofJs (compose a b (boolOf p "compatible") (boolOf p "stronger_premise")) fun c =>
        value (.obj [("disposition", .str (dispositionTag c.disposition)),
          ("obligations", .arr (c.obligations.map Json.str)), ("ceiling", .int c.ceiling)])
    | _, _ => unknownInput "judgment")
  | "aur_compose_report" => some (match sealedOf? (sub p "left" |> fun j => match j with
      | .obj kvs => .obj (kvs ++ [("edition", .str "e")]) | o => o),
      sealedOf? (sub p "right" |> fun j => match j with | .obj kvs => .obj (kvs ++ [("edition", .str "e")]) | o => o) with
    | some a, some b => ofJ (composeReport a.disposition b.disposition (str p "reported"))
    | _, _ => unknownInput "disposition")
  | "aur_lineage" => some (ofJ (carryLineage (boolOf p "generated") (str p "locator") (str p "role") (boolOf p "role_matters")))
  | "aur_discharge" => some (ofJ (discharge (str p "closes_by") (str p "evidence_type")))
  | "aur_render" => some (ofJ (render (strs p "shown") (str p "label")))
  | "aur_supersede" => some (ofJ (supersede (strs p "lineage") (str p "refusal") (boolOf p "successor_edge")))
  | "aur_flag" => some (ofJ (representKinds (strs p "flagged")))
  | "aur_negative" => some (ofJ (readNegative (str p "basis") (str p "conclusion")))
  | "aur_world" => some (ofJ (formWorld ((p.getInt? "level").map Int.toNat) (strs p "laws") (strs p "sources")
      (str p "merge") (strs p "import_obligations")))
  | "aur_manifest" => some (ofJ (manifestation (str p "world") (str p "species") (strs p "operations")))
  | "aur_transport" => some (ofJ (useTransport (((p.getArr? "transports").getD []).map fun t =>
      ⟨str t "source", str t "target", str t "predicate", str t "edition", str t "history"⟩)
      (str p "source") (str p "target") (str p "predicate")))
  | "aur_receipt" => some (ofJ (presentAsReceipt (match str p "record" with
      | "receipt" => .receipt (str p "checker") (str p "subject") (str p "environment")
      | "proposition" => .proposition (str p "claim")
      | _ => .declaration (str p "claim"))))
  | "aur_reconstruct" => some (ofJ (reconstruct (pairsOf ((p.get? "candidates").getD .null) "id" "distinguishing")
      (str p "equivalence") (p.getStr? "selected") (boolOf p "selection_authority")))
  | "aur_descent" => some (ofJ (reportEffectivity (str p "checked") (str p "reported")))
  | "aur_alien" => some (ofJ (alienTransport (boolOf p "crosses_boundary") (strs p "bridge")))
  | "aur_identity" => some (identity p)
  | "aur_retag" => some (ofJ (retag (natOf p "from") (natOf p "to")))
  | "aur_use" => some (use p)
  | "aur_mixed" => some (match Rung.ofIndex? (natOf p "left_rank"), Rung.ofIndex? (natOf p "right_rank") with
    | some a, some b => ofJs (composeMixed a b ((strs p "left_eliminations").filterMap Elim.ofName?)
        ((strs p "right_eliminations").filterMap Elim.ofName?) (boolOf p "as_boolean")) fun (r, es) =>
        value (.obj [("rank", .str r.tag), ("permitted_eliminations", .arr (es.map (Json.str ·.name)))])
    | _, _ => unknownInput "rank")
  | "aur_refusal" => some (match Rung.ofIndex? (natOf p "rank") with
    | some r => ofJ (readRefusal ⟨r, str p "missing", str p "closing"⟩ (str p "read_as"))
    | none => unknownInput "rank")
  | "aur_ledger" => some (ofJ (checkLedger (str p "label") ((p.get? "ledger").map ledgerOf)))
  | "aur_view" => some (ofJ (useView (ledgerOf (sub p "ledger")) (str p "use")))
  | "aur_claim" => some (ofJ (inferClaim (str p "established") (str p "inferred")))
  | "aur_collapse" => some (ofJ (requestCollapse (boolOf p "derived") (strs p "missing") (str p "reported_as")))
  | "aur_histories" => some (match ((p.getArr? "histories").getD []).mapM historyOf? with
    | some hs => ofJ (mergeHistories hs)
    | none => unknownInput "history")
  | "aur_noncollapse" => some (ofJ (citeNonCollapse (str p "cited_as")))
  | "aur_decidable" => some (ofJ (claimDecidable (str p "fragment") (str p "procedure")))
  | "aur_replay" => some (ofJ (citeReplay (str p "cited_as")))
  | _ => none

def judgments : List String :=
  ["aur_status", "aur_artefact", "aur_combine", "aur_read", "aur_scope", "aur_parse", "aur_correct", "aur_edition",
   "aur_compose", "aur_compose_report", "aur_lineage", "aur_discharge", "aur_render", "aur_supersede", "aur_flag", "aur_negative", "aur_world",
   "aur_manifest", "aur_transport", "aur_receipt", "aur_reconstruct", "aur_descent", "aur_alien", "aur_identity",
   "aur_retag", "aur_use", "aur_mixed", "aur_refusal", "aur_ledger", "aur_view", "aur_claim", "aur_collapse",
   "aur_histories", "aur_noncollapse", "aur_decidable", "aur_replay"]

def routeAll (p : Json) (kernelHash : String) (authorities : List String) : Json :=
  (route54? p).getD (JudgeK0.routeAll p kernelHash authorities)

end GaiMua.JudgeAurora
