import GaiMua.Engine.Server.JudgeLanguage
import GaiMua.Core.Language.Grounding
import GaiMua.Core.Formal.Fidelity

/-!
# The `judge` method for grounding and target fidelity (Chapters 51 and 68, Problem 5)

* `grd_*` — Chapter 51 (`GaiMua.Language.Grounding`).
* `fid_certify` — the fidelity certificate checker of Problem 5 (`GaiMua.Formal.Fidelity.checkCertificate`), returning
  on acceptance the canonical Lean statement and its seal; `fid_bind` binds a receipt of the kernel's `check` method to
  a certified target (`bindReceipt`). The other `fid_*` routes are the judgments of Chapter 68.
-/

namespace GaiMua.JudgeFormal

open Judge JudgeUniverse JudgeTre

/-! ## Chapter 51 -/

open Language.Grounding in
partial def formulaOf? (j : Json) : Option Formula :=
  let two (k : String) (mk : Formula → Formula → Formula) : Option Formula := match j.get? k with
    | some (.arr [a, b]) => do pure (mk (← formulaOf? a) (← formulaOf? b))
    | _ => none
  let binder (k : String) (mk : String → String → Formula → Formula) : Option Formula := match j.get? k with
    | some (.arr [.str v, .str d, b]) => do pure (mk v d (← formulaOf? b))
    | _ => none
  match j.getInt? "atom", j.get? "top", j.get? "not" with
  | some n, _, _ => some (.atom n.toNat)
  | _, some _, _ => some .top
  | _, _, some f => (formulaOf? f).map .not
  | _, _, _ => (two "and" .and).orElse fun _ => (two "or" .or).orElse fun _ => (two "imp" .imp).orElse fun _ =>
      (two "iff" .iff).orElse fun _ => (binder "all" .all).orElse fun _ => (binder "ex" .ex).orElse fun _ =>
      binder "ex!" .exUnique

open Language.Grounding in
def targetOf? (j : Json) : Option Target := do
  pure ⟨← (j.get? "statement").bind formulaOf?, strsOf ((j.get? "binders").getD .null),
    ← ((j.getArr? "hypotheses").getD []).mapM formulaOf?, strsOf ((j.get? "universes").getD .null), str j "scope"⟩

open Language.Grounding in
def levelsOf (j : Json) : Option (List (String × Level)) :=
  match j with
  | .arr xs => xs.mapM fun c => do pure (str c "coordinate", ← Level.ofTag? (str c "level"))
  | _ => none

open Language.Grounding in
def route51? (p : Json) : Option Json :=
  match str p "judgment" with
  | "grd_hash" => some (match (sub p "target" |> targetOf?) with
    | some t => .obj [("tag", .str "Success"), ("value", .obj [("target_hash", .str (targetHash t))])]
    | none => reject "F-GRD-TARGET-DRIFT" "target" "the target is a formula with its binders, hypotheses and scope")
  | "grd_target" => some (match targetOf? (sub p "target"), targetOf? (sub p "candidate") with
    | some t, some c => ofJ (sameTarget (str p "frozen_hash") t c)
    | _, _ => reject "F-GRD-TARGET-DRIFT" "target" "the target and the candidate are formulas")
  | "grd_package" => some (ofJ (checkPackage (strs p "source_closure") (pairsOf ((p.get? "records").getD .null) "id" "kind")
      (pairsOf ((p.get? "edges").getD .null) "from" "to")
      (((p.getArr? "rank").getD []).map fun r => (str r "id", natOf r "rank")) (boolOf p "embedded")))
  | "grd_proof_complete" => some (let ds := ((p.getArr? "declarations").getD []).map fun d =>
        (⟨str d "name", str d "kind", strsOf ((d.get? "uses").getD .null)⟩ : Decl)
      ofJ (proofComplete ds (strs p "roots") (boolOf p "claimed_complete") (strs p "residuals")))
  | "grd_axioms" => some (let ds := ((p.getArr? "declarations").getD []).map fun d =>
        (⟨str d "name", str d "kind", strsOf ((d.get? "uses").getD .null)⟩ : Decl)
      ofJ (axiomsOk ds (strs p "roots") (strs p "requested")))
  | "grd_premise" => some (ofJ (premise (boolOf p "supplied") (boolOf p "quoted") (str p "marked") (natOf p "alternatives")
      (boolOf p "kept_separate")))
  | "grd_omit" => some (ofJ (omitPremise (str p "reason")))
  | "grd_inverse" => some (ofJ (inverse (str p "candidate") (strs p "obligations") (str p "basis")))
  | "grd_witness" => some (ofJ (witness (str p "kind") (boolOf p "properties_checked")))
  | "grd_placeholder" => some (ofJ (placeholder (str p "discharged_hash") (str p "target_hash") (boolOf p "closure_clean")
      (str p "lineage_target") (str p "method")))
  | "grd_satisfiable" => some (match ((p.getArr? "hypotheses").getD []).mapM formulaOf? with
    | some hs => ofJ (satisfiable hs ((p.get? "assignment").map natsOf))
    | none => reject "F-GRD-VACUOUS-TARGET" "hypotheses" "the hypotheses are formulas")
  | "grd_residual" => some (let r := sub p "residual"
      ofJ (checkResidual ⟨str r "id", str r "node", str r "evidence", str r "reason", strsOf ((r.get? "next_actions").getD .null)⟩
        (boolOf p "taken_as_authorisation")))
  | "grd_successor" => some (ofJ (successor (strs p "old") (strs p "new") (pairsOf ((p.get? "records").getD .null) "residual" "kind")))
  | "grd_candidates" => some (ofJ (candidates (natOf p "count") (str p "output")))
  | "grd_abstention" => some (ofJ (abstention (str p "recorded_as")))
  | "grd_minimisation" => some (ofJ (minimisation (str p "kind") (str p "claimed")))
  | "grd_independence" => some (ofJ (independence (str p "basis") (str p "object_theory") (str p "metatheory") (strs p "receipts")))
  | "grd_trace" => some (ofJ (minimisedTrace (boolOf p "original_kept") (str p "derived_from")))
  | "grd_compatibility" => some (ofJ (compatibility (str p "direction") (str p "profile_version") (strs p "dimensions")
      (str p "basis")))
  | "grd_profile" => some (ofJ (reviseProfile (boolOf p "in_place") (boolOf p "activates")))
  | "grd_migration" => some (ofJ (migration (str p "from") (str p "to") (str p "trigger")))
  | "grd_grounding" => some (match levelsOf ((p.get? "coordinates").getD .null), Level.ofTag? (str p "reported") with
    | some cs, some r => ofJ (grounding cs r)
    | _, _ => reject "F-GRD-FIDELITY-MAXIMISED" "coordinates" "each coordinate carries a level")
  | "grd_record" => some (ofJ (fromRecord (str p "claim")))
  | "grd_move" => some (ofJ (moveTerm (str p "from") (str p "to") (boolOf p "tag_kept") (str p "bridge")))
  | "grd_root" => some (ofJ (rootAct (str p "root") (str p "act")))
  | "grd_layers" => some (ofJ (validationReport (pairsOf ((p.get? "report").getD .null) "layer" "judgment") (boolOf p "single")))
  | "grd_epistemic" => some (ofJ (epistemicLayer (str p "input_status") (str p "output_status")
      (boolOf p "compatibility_from_layers")))
  | "grd_attachment" => some (ofJ (attachment (str p "producer") (str p "assessor") (boolOf p "authorisation_effect")))
  | _ => none

/-! ## Chapter 68 and Problem 5 -/

open Formal.Fidelity in
partial def ntermOf? (j : Json) : Option NTerm :=
  match j.getStr? "v", j.getInt? "lit", j.getStr? "c" with
  | some x, _, _ => some (.v x)
  | _, some n, _ => some (.lit n.toNat)
  | _, _, some k => match ((j.getArr? "args").getD []) with
    | [] => some (.c0 k)
    | [a] => (ntermOf? a).map (.c1 k)
    | [a, b] => do pure (.c2 k (← ntermOf? a) (← ntermOf? b))
    | _ => none
  | _, _, _ => none

open Formal.Fidelity in
partial def npropOf? (j : Json) : Option NProp :=
  let two (k : String) (mk : NProp → NProp → NProp) : Option NProp := match j.get? k with
    | some (.arr [a, b]) => do pure (mk (← npropOf? a) (← npropOf? b))
    | _ => none
  let binder (k : String) (mk : String → String → NProp → NProp) : Option NProp := match j.get? k with
    | some b => do pure (mk (← b.getStr? "x") (← b.getStr? "ty") (← (b.get? "body").bind npropOf?))
    | none => none
  match j.getStr? "pred", j.get? "eq", j.get? "not" with
  | some k, _, _ => do pure (.pred k (← ((j.getArr? "args").getD []).mapM ntermOf?))
  | _, some (.arr [a, b]), _ => do pure (.eq (← ntermOf? a) (← ntermOf? b))
  | _, _, some q => (npropOf? q).map .not
  | _, _, _ => (two "and" .and).orElse fun _ => (two "imp" .imp).orElse fun _ =>
      (binder "all" .all).orElse fun _ => binder "ex" .ex

open Formal.Fidelity in
partial def stermOf? (j : Json) : Option STerm :=
  match j.getStr? "v", j.getInt? "lit", j.getStr? "f" with
  | some x, _, _ => some (.v x)
  | _, some n, _ => some (.lit n.toNat)
  | _, _, some w => match ((j.getArr? "args").getD []) with
    | [a] => (stermOf? a).map (.f1 w)
    | [a, b] => do pure (.f2 w (← stermOf? a) (← stermOf? b))
    | _ => none
  | _, _, _ => none

open Formal.Fidelity in
def atomOf? (j : Json) : Option SAtom := do
  pure ⟨← j.getStr? "word", ← ((j.getArr? "args").getD []).mapM stermOf?⟩

open Formal.Fidelity in
def sstmtOf? (j : Json) : Option SStmt := do
  let qs ← ((j.getArr? "quantifiers").getD []).mapM fun q => do
    let k ← match q.getStr? "q" with
      | some "forall" => some Quant.forall_
      | some "exists" => some Quant.exists_
      | _ => none
    pure (k, str q "var", str q "sort")
  pure ⟨str j "locator", qs, ← ((j.getArr? "hypotheses").getD []).mapM atomOf?, ← (j.get? "conclusion").bind atomOf?⟩

open Formal.Fidelity in
def libOf (j : Json) : List LibEntry :=
  match j with
  | .arr xs => xs.map fun e => ⟨str e "word", str e "const", str e "kind", natOf e "arity"⟩
  | _ => []

open Formal.Fidelity in
def certificateOf? (j : Json) : Option Certificate := do
  pure ⟨← (j.get? "source").bind sstmtOf?, ← (j.get? "target").bind npropOf?, pairsOf ((j.get? "map").getD .null) "word" "const",
    str j "relation"⟩

open Formal.Fidelity in
def route68? (p : Json) : Option Json :=
  match str p "judgment" with
  | "fid_certify" => some (match certificateOf? (sub p "certificate") with
    | none => reject "F-FID-SIMILARITY-SCORE" "certificate"
        "a certificate binds a source statement of the declared fragment, a formal target and a map of definitions"
    | some c => match checkCertificate (libOf ((p.get? "library").getD .null)) c with
      | .ok () => .obj [("tag", .str "Success"), ("value", .obj [("relation", .str c.relation),
          ("lean_statement", .str (leanStatement c.target)), ("seal", .str (targetSeal c.target)),
          ("decided_by", .str "GaiMua.Formal.Fidelity.checkCertificate_sound (ring R1)")])]
      | .error e => reject e.code e.field e.detail)
  | "fid_bind" => some (match certificateOf? (sub p "certificate") with
    | none => reject "F-FID-SIMILARITY-SCORE" "certificate" "the certificate does not parse"
    | some c => ofJ (bindReceipt c (str p "outcome") (str p "statement_sha256") (strs p "axioms")))
  | "fid_consequence" => some (ofJ (drawConsequence (str p "relation") (str p "consequence") (str p "support")))
  | "fid_decoder" => some (ofJ (decodedWitness (str p "relation") (str p "decoder_evidence") (boolOf p "read_as_refutation")))
  | "fid_roundtrip" => some (ofJ (roundTripEquality (str p "notion") (str p "basis")))
  | "fid_policy" => some (ofJ (policyPrecommitted (natOf p "sealed_at") (natOf p "result_at") (str p "sealed_digest")
      (str p "current_digest")))
  | "fid_seal" => some (ofJ (sealOver (str p "carrier")))
  | "fid_profile" => some (ofJ (checkProfile (strs p "supported") (listOpt p "unsupported")
      (pairsOf ((p.get? "request").getD .null) "key" "value")))
  | "fid_transaction" => some (match transaction (boolOf p "source_face") (boolOf p "backend_face") (p.getStr? "evidence")
      (p.getStr? "checker_profile") (boolOf p "scope_face") with
    | .ok r => .obj [("tag", .str "Success"), ("value", .obj [("disposition", .str r)])]
    | .error e => reject e.code e.field e.detail)
  | "fid_normalised" => some (match normalisedResult (str p "relation") (str p "consequence") (boolOf p "checker_ran")
      (boolOf p "accepted") (str p "wording") with
    | .ok r => .obj [("tag", .str "Success"), ("value", .obj [("asserts", .str r)])]
    | .error e => reject e.code e.field e.detail)
  | "fid_relation" => some (ofJ (claimRelation (str p "required") (str p "established") (str p "recorded_as") (str p "residual")))
  | _ => none

def judgments : List String :=
  ["grd_hash", "grd_target", "grd_package", "grd_proof_complete", "grd_axioms", "grd_premise", "grd_omit", "grd_inverse",
   "grd_witness", "grd_placeholder", "grd_satisfiable", "grd_residual", "grd_successor", "grd_candidates",
   "grd_abstention", "grd_minimisation", "grd_independence", "grd_trace", "grd_compatibility", "grd_profile",
   "grd_migration", "grd_grounding", "grd_record", "grd_move", "grd_root", "grd_layers", "grd_epistemic",
   "grd_attachment", "fid_certify", "fid_bind", "fid_consequence", "fid_decoder", "fid_roundtrip", "fid_policy",
   "fid_seal", "fid_profile", "fid_transaction", "fid_normalised", "fid_relation"]

def routeAll (p : Json) (kernelHash : String) (authorities : List String) : Json :=
  ((route51? p).orElse fun _ => route68? p).getD (JudgeLanguage.routeAll p kernelHash authorities)

end GaiMua.JudgeFormal
