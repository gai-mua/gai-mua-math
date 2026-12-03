import GaiMua.Engine.Server.Judge
import GaiMua.Engine.Server.JudgeTopos
import GaiMua.Core.Discovery.Duplication
import GaiMua.Core.Discovery.ProofSearch
import GaiMua.Core.Discovery.Counterexample
import GaiMua.Core.Discovery.Ledger

/-!
# The `judge` routes of Chapters 76–79: `nov_*`, `prf_*`, `cex_*`, `cmp_*`

* Chapter 76 (`GaiMua.Duplication`): `nov_assertion`, `nov_scores`, `nov_alignment`, `nov_request`, `nov_chronology`,
  `nov_relation`, `nov_equivalence`, `nov_pair`, `nov_review`, `nov_publish`, `nov_status`.
* Chapter 77 (`GaiMua.ProofSearch`): `prf_seal`, `prf_graph`, `prf_cache`, `prf_bind`, `prf_lemma`, `prf_repair`,
  `prf_obstruction`, `prf_edit`, `prf_compare`, `prf_exhaustion`, `prf_report`, `prf_endpoint`.
* Chapter 78 (`GaiMua.Counterexample`): `cex_unknown`, `cex_certify`, `cex_status`, `cex_phase`, `cex_coverage`,
  `cex_transfer`, `cex_exhaustion`, `cex_package`.
* Chapter 79 (`GaiMua.CampaignLedger`): `cmp_freeze`, `cmp_consume`, `cmp_stage`, `cmp_terminal`, `cmp_eligibility`,
  `cmp_closure`, `cmp_ledger`, `cmp_retract`, `cmp_handoff`, `cmp_replay`.

Every route returns the judgment's record or its typed refusal; nothing here decides beyond the Core judgment.
-/

namespace GaiMua.JudgeRmd

open GaiMua.Judge GaiMua.JudgeTopos GaiMua.Check GaiMua.Identity

def fld (p : Json) (k : String) : Json := (p.get? k).getD .null
def strsOf (j : Json) : List String := (arrOf j).filterMap fun | .str s => some s | _ => none
def natF (j : Json) (k : String) : Nat := ((j.getInt? k).getD 0).toNat
def optStr (j : Json) (k : String) : Option String := j.getStr? k

def ofJ {α : Type} (r : J α) (ok : α → Json) : Json :=
  match r with
  | .ok a => ok a
  | .error e => reject e.code e.field e.detail

def unit {α : Type} (r : J α) : Json := ofJ r fun _ => success

def pairsS (j : Json) (a b : String) : List (String × String) := (arrOf j).map fun e => (str e a, str e b)
def pairsN (j : Json) (a b : String) : List (String × Nat) := (arrOf j).map fun e => (str e a, natF e b)

/-! ## Chapter 76 -/

def receiptOf? (j : Json) : Option Duplication.Receipt :=
  match j with
  | .null => none
  | _ => some ⟨str j "issuer", str j "scope", str j "definitions", str j "universes", str j "axioms",
      str j "environment"⟩

def statusJ : Duplication.Status → Json
  | .potentialDuplicate => .str "potential-duplicate"
  | .noMatchInDeclaredSearch => .str "no-match-in-declared-search"
  | .noveltyUnresolved => .str "novelty-unresolved"

def route76? (p : Json) : Option Json :=
  match str p "judgment" with
  | "nov_assertion" => some (unit (Duplication.assertion (str p "kind") (str p "evidence_kind")))
  | "nov_scores" => some (unit (Duplication.scores ((arrOf (fld p "scores")).map fun s =>
      ⟨str s "domain", str s "model", str s "pipeline", str s "snapshot"⟩) (bool p "fused") (bool p "as_probability")))
  | "nov_alignment" => some (unit (Duplication.alignment (bool p "aligned") (bool p "name_match")
      (bool p "hypothesis_match") (strs p "open_bridges") (bool p "claims_duplicate")))
  | "nov_request" => some (unit (Duplication.request (str p "dimension") (str p "answered") (strs p "snapshot")
      (str p "negative_reading")))
  | "nov_chronology" => some (unit (Duplication.chronology (bool p "dates_with_kind") (str p "reading")))
  | "nov_relation" => some (unit (Duplication.relation (str p "relation") (bool p "duplicate_edge")))
  | "nov_equivalence" => some (unit (Duplication.equivalence (receiptOf? (fld p "forward"))
      (receiptOf? (fld p "backward"))))
  | "nov_pair" => some (unit (Duplication.pairStatus (str p "status") (nat p "unresolved_terms")
      (bool p "unverified_translation") (bool p "from_routing")))
  | "nov_review" => some (unit (Duplication.reviewQueue (strs p "present") (bool p "adjudicates")))
  | "nov_publish" => some (ofJ (Duplication.publish (str p "form") (str p "coverage")) fun _ =>
      value (.obj [("published", .str (Duplication.render (str p "form")))]))
  | "nov_status" => some (ofJ (Duplication.analyzerStatus (str p "status") (nat p "labels") (str p "metric")) fun s =>
      value (.obj [("analyzer_status", statusJ s)]))
  | _ => none

/-! ## Chapter 77 -/

def candidateOf (j : Json) : ProofSearch.Candidate :=
  ⟨natF j "residual_goals", natF j "holes", str j "sealed_from", strsOf (fld j "external_answers"),
    strsOf (fld j "evidence"), str j "verified_by"⟩

def pstateOf (j : Json) : ProofSearch.State :=
  ⟨str j "goal", strsOf (fld j "locals"), strsOf (fld j "universes"), strsOf (fld j "coercions"),
    strsOf (fld j "instances"), str j "reducibility"⟩

def bindingOf (j : Json) : ProofSearch.Binding :=
  ⟨str j "target", str j "context", str j "axiom_policy", str j "epoch"⟩

def boolsOf (j : Json) : List Bool := (arrOf j).filterMap fun | .bool b => some b | _ => none

def route77? (p : Json) : Option Json :=
  match str p "judgment" with
  | "prf_seal" => some (ofJ (ProofSearch.sealCandidate (candidateOf (fld p "candidate"))) fun s =>
      value (.obj [("proof_status", match s.proofStatus with | some x => .str x | none => .null),
        ("independently_verified", .bool s.independentlyVerified), ("promotion_eligible", .bool s.promotionEligible)]))
  | "prf_graph" => some (unit (ProofSearch.evidenceGraph (strs p "present") (pairsS (fld p "merged") "a" "b")))
  | "prf_cache" => some (unit (ProofSearch.cacheHit (pstateOf (fld p "cached")) (pstateOf (fld p "current"))))
  | "prf_bind" => some (unit (ProofSearch.bindReceipt (bindingOf (fld p "candidate")) (bindingOf (fld p "receipt"))
      (str p "candidate_digest") (str p "digest_after")))
  | "prf_lemma" => some (unit (ProofSearch.useLemma (bool p "admitted_by_receipt") (str p "branch")
      (boolsOf (fld p "lineages")) (str p "ground")))
  | "prf_repair" => some (unit (ProofSearch.repair (strs p "constructs") (strs p "edits") (bool p "changes_something")))
  | "prf_obstruction" => some (unit (ProofSearch.obstructionRecord (str p "phase") (strs p "causes") (bool p "collapsed")
      (str p "statement_before") (str p "statement_after")))
  | "prf_edit" => some (unit (ProofSearch.humanEdit (str p "old_digest") (str p "new_digest") (str p "reviewer")
      (str p "rationale") (strs p "exemptions")))
  | "prf_compare" => some (unit (ProofSearch.compareCampaigns (str p "key_a") (str p "key_b")
      (bool p "changed_fields_first")))
  | "prf_exhaustion" => some (unit (ProofSearch.exhaustion (strs p "fields") (bool p "pruning_recorded")
      (str p "reading")))
  | "prf_report" => some (unit (ProofSearch.reportOf (bool p "internal_failure") (str p "reported")))
  | "prf_endpoint" => some (unit (ProofSearch.endpoint (str p "endpoint")))
  | _ => none

/-! ## Chapter 78 -/

def resultJ : Counterexample.Result → Json
  | .certified d => .obj [("result", .str "certified"), ("digest", .str d)]
  | .boundedUnknown c => .obj [("result", .str "bounded-unknown"), ("coverage", .str c)]
  | .encodingFailure => .obj [("result", .str "encoding-failure")]
  | .decodeFailure => .obj [("result", .str "decode-failure")]
  | .unsupportedBackend => .obj [("result", .str "unsupported-backend")]
  | .timeout => .obj [("result", .str "timeout")]
  | .budgetExhausted => .obj [("result", .str "budget-exhausted")]
  | .partial_ => .obj [("result", .str "partial")]
  | .rejected c => .obj [("result", .str "rejected"), ("code", .str c)]

def cevidenceOf (j : Json) : Counterexample.Evidence :=
  let w := fld j "witness"
  ⟨bool j "backend_found", bool j "decodes_in_class", bool j "claim_falsified", bool j "evaluator_shares_solver",
    bool j "declared_non_independent", ⟨str w "shape", strsOf (fld w "location")⟩, str j "target_binding",
    str j "environment_binding", str j "fragment"⟩

def route78? (p : Json) : Option Json :=
  match str p "judgment" with
  | "cex_unknown" => some (ofJ (Counterexample.boundedUnknown (bool p "completed") (str p "coverage")
      (str p "relabelled")) fun r => value (resultJ r))
  | "cex_certify" => some (ofJ (Counterexample.certify (cevidenceOf (fld p "evidence")) (str p "digest")) fun r =>
      value (resultJ r))
  | "cex_status" => some (unit (Counterexample.statusChange (bool p "by_recomputed_digest")))
  | "cex_phase" => some (unit (Counterexample.phaseReads (str p "of") (str p "as")))
  | "cex_coverage" => some (unit (Counterexample.coverage (strs p "record") (boolsOf (fld p "symmetry"))
      (bool p "claims_exhausted")))
  | "cex_transfer" => some (unit (Counterexample.transfer (str p "claim_class") (str p "witness_class")
      (bool p "bridge") (bool p "weaker_antecedent") (bool p "outside_class") (bool p "floating")))
  | "cex_exhaustion" => some (unit (Counterexample.readExhaustion (str p "reading") (bool p "semantic_theorem")))
  | "cex_package" => some (unit (Counterexample.package (strs p "parts") (strs p "assumed") (nat p "declared_bound")
      (nat p "applied_bound")))
  | _ => none

/-! ## Chapter 79 -/

def freshOf : String → CampaignLedger.Fresh
  | "fresh" => .fresh
  | "stale" => .stale
  | _ => .unknown

def triplesOf (j : Json) : List (Bool × Bool × Bool) :=
  (arrOf j).map fun e => (bool e "replayed", bool e "bound", bool e "fresh")

def edgesOf (j : Json) : List (List String) := (arrOf j).map strsOf

def replayJ : CampaignLedger.Replay → Json
  | .matched => .obj [("replay", .str "matched")]
  | .diverged ds => .obj [("replay", .str "diverged"), ("dimensions", .arr (ds.map .str))]
  | .incomplete => .obj [("replay", .str "incomplete")]
  | .failed => .obj [("replay", .str "failed")]
  | .quarantined => .obj [("replay", .str "quarantined")]

def route79? (p : Json) : Option Json :=
  match str p "judgment" with
  | "cmp_freeze" => some (unit (CampaignLedger.freeze (strs p "parts") (bool p "frozen_before_run")
      (edgesOf (fld p "edges")) (strs p "epoch_ids")))
  | "cmp_consume" => some (unit (CampaignLedger.consume (str p "frozen_digest") (str p "current_digest")
      (freshOf (str p "at_freeze")) (freshOf (str p "at_consumption")) (str p "substituted_for")))
  | "cmp_stage" => some (unit (CampaignLedger.stage (str p "algorithm_class") (str p "output_class")
      (bool p "composite") (bool p "required_at_freeze") (bool p "optional_now")))
  | "cmp_terminal" => some (unit (CampaignLedger.terminalClaim (bool p "conditional") (str p "authority_ground")))
  | "cmp_eligibility" => some (unit (CampaignLedger.eligibility (triplesOf (fld p "receipts")) (strs p "service_caps")
      (bool p "attestation_as_signature")))
  | "cmp_closure" => some (unit (CampaignLedger.closure (strs p "branches_before") (strs p "branches_after")
      (str p "resolved_by") (pairsN (fld p "required") "id" "class") (bool p "hidden_by_summary")
      (pairsN (fld p "returns") "id" "class") (bool p "rewrites_predecessor") (strs p "exit_premises")))
  | "cmp_ledger" => some (unit (CampaignLedger.ledger (strs p "categories") (pairsN (fld p "reported") "category" "count")
      (str p "disposition") (bool p "decided_by_manifest") (bool p "reported_as_theorem")))
  | "cmp_retract" => some (unit (CampaignLedger.retract (str p "digest_before") (str p "digest_after")
      (bool p "absorbed") (bool p "impact_complete") (bool p "presumed_safe")))
  | "cmp_handoff" => some (unit (CampaignLedger.handoff (bool p "from_sealed_closure") (bool p "exposes_retraction")
      ((arrOf (fld p "ceilings")).filterMap fun | .int i => some i.toNat | _ => none) (nat p "exported") (str p "read_as")))
  | "cmp_replay" => some (ofJ (CampaignLedger.replay (bool p "inputs_present") (bool p "crashed") (bool p "tainted")
      (strs p "diverging") (strs p "normative") (bool p "substituted") (strs p "modes") (bool p "read_as_correctness"))
      fun r => value (replayJ r))
  | _ => none

def route? (p : Json) : Option Json :=
  (route76? p).orElse fun _ => (route77? p).orElse fun _ => (route78? p).orElse fun _ => route79? p

def judgments : List String :=
  ["nov_assertion", "nov_scores", "nov_alignment", "nov_request", "nov_chronology", "nov_relation", "nov_equivalence",
   "nov_pair", "nov_review", "nov_publish", "nov_status",
   "prf_seal", "prf_graph", "prf_cache", "prf_bind", "prf_lemma", "prf_repair", "prf_obstruction", "prf_edit",
   "prf_compare", "prf_exhaustion", "prf_report", "prf_endpoint",
   "cex_unknown", "cex_certify", "cex_status", "cex_phase", "cex_coverage", "cex_transfer", "cex_exhaustion",
   "cex_package",
   "cmp_freeze", "cmp_consume", "cmp_stage", "cmp_terminal", "cmp_eligibility", "cmp_closure", "cmp_ledger",
   "cmp_retract", "cmp_handoff", "cmp_replay"]

end GaiMua.JudgeRmd
