import GaiMua.Engine.Server.JudgeTre
import GaiMua.Core.Language.Ceiling
import GaiMua.Core.Language.Lexicon
import GaiMua.Core.Language.Notation
import GaiMua.Core.Language.Grammar
import GaiMua.Engine.Language.ShuntingYard

/-!
# The `judge` method for GMLS (Chapters 47–50)

* `gml_*` — Chapter 47 (`GaiMua.Language.Ceiling`); `gml_context` verifies the invocation context's signature under
  the kernel's pinned keys.
* `mot_*` — Chapter 48 (`GaiMua.Language.Lexicon`).
* `not_*` — Chapter 49 (`GaiMua.Language.Notation`); `not_parse` runs the profile's reference parser (ring R1) and the
  shunting-yard parser (ring R2, `Engine.ShuntingYard`) and returns the tree only when the two agree; `not_print`
  prints and checks the syntax round trip.
* `grm_*` — Chapter 50 (`GaiMua.Language.Grammar`).
-/

namespace GaiMua.JudgeLanguage

open Judge JudgeUniverse JudgeTre

/-! ## Chapter 47 -/

open Language.Ceiling in
def route47? (p : Json) (authorities : List String) : Option Json :=
  match str p "judgment" with
  | "gml_act" => some (ofJ (act (str p "act")))
  | "gml_bindings" => some (ofJ (checkBindings (pairsOf ((p.get? "authority_bindings").getD .null) "authority" "principal")))
  | "gml_agreement" => some (ofJ (fromAgreement (natOf p "components")))
  | "gml_emit" => some (ofJ (emit (str p "kind") (str p "basis")))
  | "gml_signature" => some (ofJ (readSignature (str p "as")))
  | "gml_candidate_act" => some (ofJ (actOnCandidate (str p "actor") (str p "candidate") (str p "act")))
  | "gml_context" => some (ofJ (checkContext authorities (natOf p "now") (strs p "seen_nonces") (sub p "context")))
  | "gml_consume" => some (match ((p.getArr? "deliveries").getD []).map (fun d => (str d "request_digest", natOf d "cost")) with
    | ds => match run ⟨natOf p "allowance", []⟩ ds with
      | .ok a => .obj [("tag", .str "Success"), ("value", .obj [("remaining", .int a.remaining),
          ("charged", .int a.charged.length)])]
      | .error e => reject e.code e.field e.detail)
  | "gml_entrance" => some (ofJ (entrance (str p "kind") (str p "handoff_ref")))
  | "gml_manifest" => some (ofJ (checkManifest (match p.get? "manifest" with
      | some (.obj kvs) => kvs.filterMap fun (k, v) => match v with | .str s => some (k, s) | _ => none
      | _ => [])))
  | "gml_invoke" => some (ofJ (invoke (str p "stage") (natOf p "interface") (str p "input") (str p "output")))
  | "gml_compose" => some (ofJ (compose (str p "first") (str p "second")))
  | "gml_references" => some (ofJ (checkReferences (pairsOf ((p.get? "references").getD .null) "from" "to")))
  | "gml_clear" => some (ofJ (clearQuarantine (str p "producer") (str p "clearer") (boolOf p "in_place")))
  | "gml_same" => some (match sameLanguage (str p "basis") (sub p "left") (sub p "right") with
    | .ok b => .obj [("tag", .str "Success"), ("value", .obj [("same", .bool b),
        ("left_id", .str (packageId (sub p "left"))), ("right_id", .str (packageId (sub p "right")))])]
    | .error e => reject e.code e.field e.detail)
  | "gml_payload" => some (ofJ (checkPayload (str p "payload_id") (sub p "package")))
  | "gml_role" => some (ofJ (useInRole (str p "kind") (str p "role")))
  | "gml_link" => some (ofJ (reportLink (str p "link") (pairsOf ((p.get? "evidence").getD .null) "link" "ref")))
  | "gml_roundtrip" => some (ofJ (readRoundTrip (str p "as")))
  | "gml_successor" => some (ofJ (successorPackage (str p "axiom_status") (strs p "old") (strs p "new") (strs p "discharged")))
  | "gml_outcome" => some (ofJ (checkOutcome (str p "kind") (str p "failure") (str p "obstruction") (strs p "claims")))
  | "gml_receipt" => some (ofJ (readReceipt (str p "predicate") (str p "scope") (str p "issuer") (str p "producer")
      (str p "read_predicate") (str p "read_scope")))
  | _ => none

/-! ## Chapter 48 -/

open Language.Lexicon in
def route48? (p : Json) : Option Json :=
  match str p "judgment" with
  | "mot_motif" => some (let m := sub p "motif"
      ofJ (checkMotif ⟨strsOf ((m.get? "support_occurrence_refs").getD .null), listOpt m "differences",
        m.getStr? "uncertainty", str m "scope", listOpt m "biases", strsOf ((m.get? "counterinstances").getD .null),
        strsOf ((m.get? "source_binding_refs").getD .null), str m "recorded_as"⟩))
  | "mot_layer" => some (match Layer.ofTag? (str p "target"), Layer.ofTag? (str p "source") with
    | some t, some s => ofJ (inferLayer t s)
    | _, _ => reject "F-MOT-LAYER-COLLAPSED" "layer" "the four layers of §48.2")
  | "mot_hint" => some (ofJ (useWorldHint (str p "as")))
  | "mot_statistic" => some (ofJ (fromStatistic (str p "use")))
  | "mot_edge" => some (ofJ (consumeEdge (str p "kind") (str p "as")))
  | "mot_scope" => some (ofJ (concludeWithin (str p "scope") (str p "claim_scope")))
  | "mot_fragment" => some (ofJ (admitFragment (str p "source_path") (strs p "lost") (boolOf p "repaired_or_bounded")))
  | "mot_grouping" => some (ofJ (useGrouping (str p "profile") (str p "as")))
  | "mot_singularise" => some (ofJ (singularise (natOf p "evidence_values") (natOf p "recorded")))
  | "mot_signature" => some (let s := sub p "signature"
      ofJ (checkSignature ⟨strsOf ((s.get? "params").getD .null), strsOf ((s.get? "explicit").getD .null),
        strsOf ((s.get? "implicit").getD .null), ((s.getArr? "deps").getD []).map fun d =>
          (str d "entry", strsOf ((d.get? "on").getD .null))⟩ (natOf p "arity") (boolOf p "depends_on_base")))
  | "mot_sort" => some (ofJ (useSort (boolOf p "opaque") (str p "use")))
  | "mot_relation" => some (ofJ (consumeRelation (str p "have") (str p "required")))
  | "mot_variance" => some (ofJ (checkVariance (natOf p "positions") (strs p "declared") (boolOf p "inferred_from_order")))
  | "mot_anchor" => some (ofJ (anchorOf (boolOf p "established") (str p "anchor")))
  | "mot_rule" => some (ofJ (asInferenceRule (str p "kind") (str p "justification")))
  | "mot_merge" => some (ofJ (merge (str p "left") (str p "right") (str p "basis")))
  | "mot_update" => some (let m : Json → Meaning := fun j =>
        ⟨str j "glyph", str j "denotation", str j "binder", str j "variance", str j "world", natOf j "version"⟩
      ofJ (update (m (sub p "old")) (m (sub p "new"))))
  | "mot_canonicalise" => some (match canonicalise (str p "original") (str p "normalised") (boolOf p "distinction_lost")
      (boolOf p "as_primitive") with
    | .ok r => .obj [("tag", .str "Success"), ("value", .obj [("recorded_as", .str r)])]
    | .error e => reject e.code e.field e.detail)
  | "mot_successor" => some (ofJ (successorLexeme (strs p "old") (strs p "new") (strs p "resolved")))
  | "mot_renderings" => some (ofJ (judgeRenderings (str p "nf_left") (str p "nf_right") (str p "judgment_left")
      (str p "judgment_right")))
  | "mot_resolve" => some (ofJ (resolve (str p "family") (str p "version") (str p "namespace") (str p "world")))
  | "mot_migrate" => some (ofJ (migrate (str p "transition") (str p "evidence") (boolOf p "ambiguous_text")
      (str p "bound_to")))
  | "mot_overload" => some (ofJ (overload (boolOf p "declared_by_version") (boolOf p "deterministic")))
  | "mot_form" => some (ofJ (admitForm (str p "form") (strs p "existing") (boolOf p "collision_checked")
      (str p "resolution")))
  | _ => none

/-! ## Chapter 49 -/

open Language.Notation in
def assocOf : String → Assoc
  | "left" => .left | "right" => .right | _ => .none_

open Language.Notation in
def tableOf (j : Json) : Table :=
  match j with
  | .arr xs => xs.map fun o => (str o "op", natOf o "precedence", assocOf (str o "assoc"))
  | _ => []

open Language.Notation in
def tokenOf (j : Json) : Option Token :=
  match j.getStr? "ident", j.getStr? "op", j.getStr? "paren" with
  | some s, _, _ => some (.ident s)
  | _, some o, _ => some (.op o)
  | _, _, some "(" => some .lparen
  | _, _, some ")" => some .rparen
  | _, _, _ => none

open Language.Notation in
def tokenJ : Token → Json
  | .ident s => .obj [("ident", .str s)]
  | .op o => .obj [("op", .str o)]
  | .lparen => .obj [("paren", .str "(")]
  | .rparen => .obj [("paren", .str ")")]

open Language.Notation in
partial def treeOf? (j : Json) : Option Tree :=
  match j.getStr? "atom" with
  | some s => some (.atom s)
  | none => do
    let o ← j.getStr? "op"
    pure (.app o (← (j.get? "lhs").bind treeOf?) (← (j.get? "rhs").bind treeOf?))

open Language.Notation in
def treeJ : Tree → Json
  | .atom s => .obj [("atom", .str s)]
  | .app o l r => .obj [("op", .str o), ("lhs", treeJ l), ("rhs", treeJ r)]

open Language.Notation in
def lossOf? (j : Json) : Option Loss := do
  let r ← match j.getStr? "recovery" with
    | some "guaranteed" => some Recovery.guaranteed
    | some "conditional" => some Recovery.conditional
    | some "unavailable" => some Recovery.unavailable
    | _ => none
  pure ⟨str j "category", str j "distinction", str j "reason", str j "condition", r⟩

def lossesOf (j : Json) : Option (List Language.Notation.Loss) := match j with
  | .arr xs => xs.mapM lossOf?
  | _ => some []

open Language.Notation in
def route49? (p : Json) : Option Json :=
  match str p "judgment" with
  | "not_authoritative" => some (ofJ (authoritative (str p "representation")))
  | "not_parse" => some (match ((p.getArr? "tokens").getD []).mapM tokenOf with
    | none => reject "F-NOT-SURFACE-AUTHORITATIVE" "tokens" "the input is a list of tokens"
    | some ts =>
      let t := tableOf ((p.get? "profile").getD .null)
      let second := match p.get? "second_tree" with
        | some j => treeOf? j
        | none => Engine.ShuntingYard.parse t ts
      match checkParsers (parse t ts) second with
      | .ok tree => .obj [("tag", .str "Success"), ("value", .obj [("tree", treeJ tree)])]
      | .error e => reject e.code e.field e.detail)
  | "not_print" => some (match (p.get? "tree").bind treeOf? with
    | none => reject "F-NOT-SURFACE-AUTHORITATIVE" "tree" "the input is a typed syntax tree"
    | some tree =>
      let t := tableOf ((p.get? "profile").getD .null)
      .obj [("tag", .str "Success"), ("value", .obj [("tokens", .arr ((print t tree).map tokenJ)),
        ("syntax_round_trip", .bool (syntaxRoundTrip t tree))])])
  | "not_raw_text" => some (ofJ (fromRawText (str p "introduces")))
  | "not_environment" => some (ofJ (checkPrintEnvironment (pairsOf ((p.get? "environment").getD .null) "key" "value")
      (str p "basis")))
  | "not_profile" => some (ofJ (checkProfile (str p "label") (strs p "items") (natOf p "layers") (str p "resolution")
      (str p "recovery_target")))
  | "not_identify" => some (ofJ (identifyProfile (str p "basis") (str p "target") (str p "claim")))
  | "not_receive" => some (ofJ (receive (p.getStr? "carried") (strs p "compatible") (str p "action")))
  | "not_contract" => some (ofJ (claimContract (str p "provided") (str p "claimed")))
  | "not_exact" => some (ofJ (exactReproduction (boolOf p "source_retained") (str p "basis")))
  | "not_candidates" => some (ofJ (resolveCandidates (natOf p "candidates") (natOf p "budget") (str p "returned")))
  | "not_frontier" => some (ofJ (beyondFrontier (p.getStr? "frontier") (strs p "claimed_recoverable")
      (strs p "loss_recorded")))
  | "not_losses" => some (match lossesOf ((p.get? "record").getD .null) with
    | some r => ofJ (checkLossRecord (strs p "omitted") r)
    | none => reject "F-NOT-LOSS-ABSENT" "loss_record" "each entry names its recoverability")
  | "not_compose" => some (match lossesOf ((p.get? "inherited").getD .null), lossesOf ((p.get? "composed").getD .null) with
    | some i, some c => ofJ (compose i c)
    | _, _ => reject "F-NOT-LOSS-UPGRADED" "loss_record" "each entry names its recoverability")
  | "not_claim" => some (match lossesOf ((p.get? "record").getD .null) with
    | some r => ofJ (claimAgainst (str p "claim") r)
    | none => reject "F-NOT-FIDELITY-CLAIMED" "loss_record" "each entry names its recoverability")
  | "not_normalise" => some (ofJ (normalise (boolOf p "declared") (boolOf p "recorded") (boolOf p "source_identifies")
      (str p "purpose")))
  | "not_merge" => some (ofJ (mergeIdentifiers (str p "left") (str p "right")))
  | "not_glyph" => some (ofJ (selectGlyph (str p "glyph") (strs p "active")))
  | "not_channel" => some (ofJ (visualDistinction (boolOf p "structural_channel") (boolOf p "loss_declared")))
  | "not_controls" => some (ofJ (scanControls (str p "surface")))
  | "not_equal_printings" => some (ofJ (fromEqualPrintings (str p "claimed")))
  | "not_declaration" => some (ofJ (checkDeclaration ((p.getInt? "ambiguity_budget").map Int.toNat)
      (str p "exact_source_policy") (strs p "accessibility") (boolOf p "proposition_bearing") (str p "claim_artifact")))
  | "not_alternative" => some (ofJ (satisfies (str p "original") (str p "accepted") (str p "failed_component")))
  | "not_migrate" => some (ofJ (migrateProfile (strs p "changed") (strs p "new_losses") (strs p "review")
      (boolOf p "alters_parsing") (boolOf p "identified")))
  | _ => none

/-! ## Chapter 50 -/

open Language.Grammar in
def verdictOf (j : Json) : Verdict :=
  match j.getStr? "verdict" with
  | some "accepted" => .accepted
  | some "refused" => .refused (str j "reason")
  | _ => .notAttempted

open Language.Grammar in
partial def termOf? (j : Json) : Option Term :=
  match j.getStr? "var" with
  | some x => some (.var x)
  | none => do
    let c ← j.getStr? "con"
    let args ← ((j.getArr? "args").getD []).mapM fun a => do
      pure (pairsOf ((a.get? "binders").getD .null) "var" "sort", ← (a.get? "body").bind termOf?)
    pure (.con c args)

open Language.Grammar in
def packageOf (j : Json) : Package :=
  ⟨str j "version", ((j.getArr? "constructors").getD []).map (fun c =>
      ⟨str c "name", ((c.getArr? "args").getD []).map (fun a => (strsOf ((a.get? "binder_sorts").getD .null), str a "sort")),
        str c "result"⟩), boolOf j "shadowing", boolOf j "alpha_insensitive"⟩

open Language.Grammar in
def verdictJ : Verdict → Json
  | .accepted => .obj [("verdict", .str "accepted")]
  | .refused r => .obj [("verdict", .str "refused"), ("reason", .str r)]
  | .notAttempted => .obj [("verdict", .str "not-attempted")]

open Language.Grammar in
def judgeExpression (p : Json) : Json :=
  match (p.get? "term").bind termOf? with
  | none => reject "F-GRM-STAGES-CONFLATED" "term" "the expression is a term of the binding language"
  | some t =>
    let v := judge (packageOf (sub p "package")) (boolOf p "parsed") (pairsOf ((p.get? "context").getD .null) "var" "sort") t
    .obj [("tag", .str "Success"), ("value", .obj [("parse", verdictJ v.parse), ("scope", verdictJ v.scope),
      ("formation", verdictJ v.formation), ("inference", verdictJ v.inference), ("validation", verdictJ v.validation),
      ("stage", .str (stage v)), ("decided_by", .str "GaiMua.Language.Grammar.judge (ring R1)")])]

open Language.Grammar in
def route50? (p : Json) : Option Json :=
  match str p "judgment" with
  | "grm_judge" => some (judgeExpression p)
  | "grm_verdicts" => some (let v := sub p "verdicts"
      ofJ (checkVerdicts ⟨verdictOf (sub v "parse"), verdictOf (sub v "scope"), verdictOf (sub v "formation"),
        verdictOf (sub v "inference"), verdictOf (sub v "validation")⟩))
  | "grm_read" => some (ofJ (readVerdict (str p "stage") (str p "claimed")))
  | "grm_metatheory" => some (ofJ (metatheory (str p "route")))
  | "grm_hierarchy" => some (ofJ (sortHierarchy (boolOf p "declared_by_package")))
  | "grm_structural" => some (ofJ (structuralRule (str p "rule") (strs p "declared")))
  | "grm_binding" => some (ofJ (bindingFrom (str p "source")))
  | "grm_alpha" => some (ofJ (alphaCompare ⟨"", [], true, boolOf p "alpha_insensitive"⟩))
  | "grm_apply_rule" => some (ofJ (applyRule ⟨.accepted, verdictOf (sub p "scope"), .notAttempted, .notAttempted,
      .notAttempted⟩))
  | "grm_require_formed" => some (let v := sub p "verdicts"
      ofJ (requireFormed ⟨verdictOf (sub v "parse"), verdictOf (sub v "scope"), verdictOf (sub v "formation"),
        .notAttempted, .notAttempted⟩))
  | "grm_substitution" => some (let s := sub p "substitution"
      ofJ (checkSubstitution ⟨pairsOf ((s.get? "source").getD .null) "var" "sort",
        pairsOf ((s.get? "target").getD .null) "var" "sort", pairsOf ((s.get? "images").getD .null) "var" "image",
        str s "unmapped", str s "under_binders", str s "order", str s "version"⟩))
  | "grm_read_substitution" => some (ofJ (readSubstitution (str p "as")))
  | "grm_compile_rule" => some (ofJ (compileRule (strs p "modes") (strs p "freshness") (strs p "conversions")
      (strs p "evidence") (boolOf p "from_display")))
  | "grm_preservation" => some (ofJ (checkPreservation (((p.getArr? "dispositions").getD []).map fun d =>
      (str d "kind", str d "validator", str d "evidence"))))
  | "grm_transition" => some (ofJ (transition (str p "current") (str p "next") (boolOf p "validation_passed")
      (str p "activated_by")))
  | "grm_new_version" => some (ofJ (newVersion (str p "initial")))
  | "grm_certificate" => some (ofJ (readCertificate (str p "as")))
  | "grm_suite" => some (ofJ (readSuite (str p "as")))
  | "grm_world" => some (ofJ (interpretationWorld (str p "world")))
  | "grm_satisfaction" => some (ofJ (satisfaction (strs p "holding") (boolOf p "as_label")))
  | "grm_gap" => some (ofJ (recordGap (str p "kind") (str p "establishes")))
  | "grm_coherence" => some (ofJ (coherence (str p "relation") (str p "isomorphism") (boolOf p "reported_strict")))
  | "grm_unresolved" => some (ofJ (unresolvedCoherence (boolOf p "blocks_assembly") (boolOf p "invalidates_fragments")))
  | "grm_change" => some (ofJ (changeArtifact (boolOf p "admitted") (boolOf p "in_place") (str p "predecessor")))
  | "grm_contract" => some (ofJ (checkContract (strs p "rely_on") (strs p "must_not_infer")
      (pairsOf ((p.get? "fidelity").getD .null) "dimension" "value")))
  | "grm_generated" => some (let rule : Json → GenRule := fun r =>
        ⟨strsOf ((r.get? "references").getD .null), strsOf ((r.get? "telescope").getD .null),
         ((r.getArr? "deps").getD []).map (fun d => (str d "entry", strsOf ((d.get? "on").getD .null))),
         ((r.getArr? "binder_boundaries").getD []).map strsOf, strsOf ((r.get? "premises").getD .null),
         strsOf ((r.get? "normalised_premises").getD .null), boolOf r "equivalence_obligation", r.getStr? "equality",
         (strs r "input_status").filterMap statusOf?, ((r.getStr? "status").bind statusOf?).getD .Q⟩
      ofJ (checkGenerated (strs p "declared") (((p.getArr? "rules").getD []).map rule)))
  | _ => none

def judgments : List String :=
  ["gml_act", "gml_bindings", "gml_agreement", "gml_emit", "gml_signature", "gml_candidate_act", "gml_context",
   "gml_consume", "gml_entrance", "gml_manifest", "gml_invoke", "gml_compose", "gml_references", "gml_clear",
   "gml_same", "gml_payload", "gml_role", "gml_link", "gml_roundtrip", "gml_successor", "gml_outcome", "gml_receipt",
   "mot_motif", "mot_layer", "mot_hint", "mot_statistic", "mot_edge", "mot_scope", "mot_fragment", "mot_grouping",
   "mot_singularise", "mot_signature", "mot_sort", "mot_relation", "mot_variance", "mot_anchor", "mot_rule",
   "mot_merge", "mot_update", "mot_canonicalise", "mot_successor", "mot_renderings", "mot_resolve", "mot_migrate",
   "mot_overload", "mot_form", "not_authoritative", "not_parse", "not_print", "not_raw_text", "not_environment",
   "not_profile", "not_identify", "not_receive", "not_contract", "not_exact", "not_candidates", "not_frontier",
   "not_losses", "not_compose", "not_claim", "not_normalise", "not_merge", "not_glyph", "not_channel",
   "not_controls", "not_equal_printings", "not_declaration", "not_alternative", "not_migrate", "grm_verdicts",
   "grm_read", "grm_metatheory", "grm_hierarchy", "grm_structural", "grm_binding", "grm_alpha", "grm_apply_rule",
   "grm_require_formed", "grm_substitution", "grm_read_substitution", "grm_compile_rule", "grm_preservation",
   "grm_transition", "grm_new_version", "grm_certificate", "grm_suite", "grm_world", "grm_satisfaction", "grm_gap",
   "grm_coherence", "grm_unresolved", "grm_change", "grm_contract", "grm_generated", "grm_judge"]

def routeAll (p : Json) (kernelHash : String) (authorities : List String) : Json :=
  ((((route47? p authorities).orElse fun _ => route48? p).orElse fun _ => route49? p).orElse fun _ => route50? p).getD
    (JudgeTre.routeAll p kernelHash)

end GaiMua.JudgeLanguage
