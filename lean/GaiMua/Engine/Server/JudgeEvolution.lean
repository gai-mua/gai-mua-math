import GaiMua.Engine.Server.Judge
import GaiMua.Engine.Server.JudgePromote
import GaiMua.Core.Evolution.Constitution
import GaiMua.Core.Evolution.Context
import GaiMua.Core.Evolution.Reward
import GaiMua.Core.Evolution.Learners
import GaiMua.Core.Evolution.Coherence
import GaiMua.Core.Evolution.Promotion

/-!
# The `judge` routes of Part X: `evc_*` (80), `mec_*` (81), `rwd_*` (82), `lrn_*` (83), `dcc_*` (84), `pro_*` (85)

Every route calls one judgment of Part X with its arguments given positionally in `args`, in the order of the Lean
signature: a string, a boolean, a natural number, a list of strings, booleans or naturals, or a typed value (a reward
coordinate by its name, a reward value as in `prm_gate`, a reward record, an enumeration by its constructor name).
A missing or mistyped argument is read as the empty value of its type, never coerced into a pass: every judgment
refuses the empty reading of its required fields. The result is the judgment's record (`reprStr` for enumerations)
or its typed refusal.
-/

namespace GaiMua.JudgeEvolution

open GaiMua.Judge GaiMua.JudgeTopos GaiMua.Check GaiMua.Identity

def args (p : Json) : List Json := arrOf ((p.get? "args").getD .null)

def s (a : List Json) (i : Nat) : String := match a[i]? with | some (.str x) => x | _ => ""
def b (a : List Json) (i : Nat) : Bool := match a[i]? with | some (.bool x) => x | _ => false
def n (a : List Json) (i : Nat) : Nat := match a[i]? with | some (.int x) => x.toNat | _ => 0
def ss (a : List Json) (i : Nat) : List String :=
  (arrOf ((a[i]?).getD .null)).filterMap fun | .str x => some x | _ => none
def bs (a : List Json) (i : Nat) : List Bool :=
  (arrOf ((a[i]?).getD .null)).filterMap fun | .bool x => some x | _ => none
def ns (a : List Json) (i : Nat) : List Nat :=
  (arrOf ((a[i]?).getD .null)).filterMap fun | .int x => some x.toNat | _ => none
def pairs (a : List Json) (i : Nat) : List (String × String) :=
  (arrOf ((a[i]?).getD .null)).filterMap fun | .arr [.str x, .str y] => some (x, y) | _ => none

def ofJ {α : Type} (r : J α) (ok : α → Json) : Json :=
  match r with
  | .ok v => ok v
  | .error e => reject e.code e.field e.detail

def unit {α : Type} (r : J α) : Json := ofJ r fun _ => success
def shown {α : Type} [Repr α] (r : J α) : Json := ofJ r fun v => value (.obj [("result", .str (reprStr v))])

def malformed (field : String) : Json := reject "F-EVC-INCOMPATIBLE-SCHEMA" field "the argument does not parse"

/-! ## Chapter 80 -/

open GaiMua.Evolution in
def route80? (p : Json) : Option Json :=
  let a := args p
  match str p "judgment" with
  | "evc_act" => some (unit (act (s a 0) (s a 1) (b a 2) (s a 3)))
  | "evc_envelope" => some (unit (envelope (ss a 0) (s a 1) (s a 2)))
  | "evc_independence" => some (shown (independence (s a 0) (ss a 1) (b a 2) (b a 3) (b a 4)))
  | "evc_change_class" => some (unit (changeClass (s a 0)))
  | "evc_bound" => some (unit (bound (s a 0) (s a 1) (s a 2) (s a 3) (b a 4) (b a 5)))
  | "evc_discharge" => some (unit (discharge (s a 0) (s a 1) (b a 2)))
  | "evc_masked" => some (shown (masked (b a 0) (ss a 1) (s a 2)))
  | "evc_improvement" => some (unit (improvement (ss a 0) (s a 1) (b a 2) (ss a 3) (b a 4) (b a 5)))
  | "evc_clock_change" => some (unit (clockChange (s a 0) (s a 1)))
  | "evc_clock_export" => some (unit (clockExport (ss a 0) (b a 1) (b a 2) (b a 3)))
  | "evc_terminate" => some (unit (terminate (s a 0) (s a 1) (s a 2) (b a 3)))
  | "evc_use_contract" => some (unit (useContract (s a 0) (s a 1)))
  | "evc_run" => some (unit (run (s a 0) (s a 1) (s a 2)))
  | "evc_algorithm_effect" => some (unit (algorithmEffect (s a 0) (s a 1) (ss a 2)))
  | "evc_coverage" => some (unit (coverage (ss a 0) (ss a 1)))
  | _ => none

/-! ## Chapter 81 -/

def gateOf : String → Option EvolutionContext.Gate
  | "preserved" => some .preserved
  | "violated" => some .violated
  | "unsupported" => some .unsupported
  | "bounded-unknown" => some .boundedUnknown
  | _ => none

open GaiMua.EvolutionContext in
def route81? (p : Json) : Option Json :=
  let a := args p
  match str p "judgment" with
  | "mec_passport" => some (unit (passport (ss a 0) (ss a 1)))
  | "mec_context_ref" => some (unit (contextRef (s a 0) (n a 1) (b a 2) (b a 3)))
  | "mec_register" => some (unit (register (ss a 0) (ss a 1) (ss a 2) (ss a 3) (ss a 4) (b a 5)))
  | "mec_protocol" => some (unit (protocol (b a 0) (b a 1) (b a 2) (b a 3)))
  | "mec_subject" => some (unit (subject (ss a 0) (ss a 1) (b a 2)))
  | "mec_kernel_on" => some (unit (kernelOn (b a 0) (b a 1) (b a 2) (b a 3) (n a 4)))
  | "mec_observation" => some (unit (observation (ss a 0) (b a 1) (ss a 2)))
  | "mec_belief" => some (unit (belief (s a 0) (b a 1) (ss a 2)))
  | "mec_history" => some (unit (history (ss a 0) (b a 1) (b a 2) (ss a 3)))
  | "mec_curriculum" => some (unit (curriculum (b a 0) (b a 1) (s a 2)))
  | "mec_credit" => some (shown (credit (ss a 0) (s a 1)))
  | "mec_mask" => some (ofJ (mask (ss a 0) (ss a 1) (b a 2)) fun m => value (.obj [("mask", .arr (m.map .str))]))
  | "mec_policy_support" => some (unit (policySupport (ss a 0) (ss a 1) (ss a 2)))
  | "mec_rank" => some (match (ss a 0).mapM gateOf with
      | some g => shown (rank g (ns a 1) (b a 2))
      | none => malformed "gate")
  | "mec_admissible" => some (unit (admissible (ss a 0) (b a 1) (b a 2) (n a 3)))
  | "mec_compare" => some (unit (compare (b a 0) (b a 1)))
  | "mec_port" => some (unit (port (s a 0) (b a 1)))
  | "mec_lineage" => some (unit (lineage (b a 0) (b a 1) (b a 2) (b a 3) (s a 4)))
  | "mec_readiness" => some (unit (readiness (b a 0) (bs a 1) (ss a 2)))
  | "mec_morphism" => some (unit (morphism (ss a 0) (s a 1) (b a 2) (b a 3)))
  | "mec_family" => some (unit (family (n a 0) (s a 1) (b a 2) (ss a 3)))
  | "mec_snapshot" => some (unit (snapshot (s a 0) (s a 1) (ss a 2)))
  | "mec_generate" => some (unit (generate (b a 0) (b a 1) (ss a 2)))
  | "mec_campaign" => some (unit (campaign (ns a 0) (n a 1) (n a 2)))
  | _ => none

/-! ## Chapter 82 -/

open GaiMua.Reward in
def route82? (p : Json) : Option Json :=
  let a := args p
  let coord (i : Nat) : Option Coord := JudgePromote.coordOf? (s a i)
  let record (i : Nat) : Option (List (Coord × Value)) := JudgePromote.recordOf? ((a[i]?).getD .null)
  match str p "judgment" with
  | "rwd_coordinates" => some (unit (coordinates (ss a 0)))
  | "rwd_ground" => some (match coord 0 with
      | some c => unit (ground c (s a 1))
      | none => malformed "coordinate")
  | "rwd_version" => some (unit (version (ss a 0) (b a 1) (b a 2)))
  | "rwd_aggregate" => some (unit (aggregate (ss a 0) (s a 1) (b a 2)))
  | "rwd_numeric" => some (match JudgePromote.valueOf? ((a[0]?).getD .null) with
      | some v => unit (numeric v ((a[1]?).bind JudgePromote.ratOf?) (s a 2))
      | none => malformed "value")
  | "rwd_evaluate" => some (match record 1 with
      | some r => ofJ (evaluate (b a 0) r) fun _ => value (.obj [("class", .str "reward-record")])
      | none => malformed "record")
  | "rwd_dominates" => some (match (ss a 0).mapM JudgePromote.coordOf?, record 1, record 2 with
      | some rq, some x, some y => value (.obj [("result", .str (reprStr (dominates rq
          (GaiMua.Discover.Promote.valueOf x) (GaiMua.Discover.Promote.valueOf y))))])
      | _, _, _ => malformed "records")
  | "rwd_front" => some (unit (front (b a 0) (ss a 1) (b a 2) (s a 3)))
  | "rwd_scalarize" => some (unit (scalarize (b a 0) (b a 1) (b a 2) (ss a 3)))
  | "rwd_policy" => some (unit (policy (b a 0) (b a 1) (b a 2) (b a 3) (ss a 4)))
  | "rwd_tie" => some (unit (tie (s a 0) (b a 1)))
  | "rwd_global_claim" => some (unit (globalClaim (b a 0) (b a 1) (b a 2) (b a 3) (b a 4)))
  | "rwd_defences" => some (unit (defences (b a 0) (b a 1) (b a 2) (b a 3) (b a 4) (b a 5) (b a 6) (s a 7)))
  | "rwd_source" => some (match coord 0 with
      | some c => unit (rewardSource c (s a 1) (b a 2))
      | none => malformed "coordinate")
  | _ => none

/-! ## Chapter 83 -/

open GaiMua.Learners in
def route83? (p : Json) : Option Json :=
  let a := args p
  match str p "judgment" with
  | "lrn_frontier" => some (unit (frontier (b a 0) (b a 1) (s a 2) (b a 3)))
  | "lrn_task" => some (unit (task (b a 0) (b a 1) (ss a 2) (b a 3)))
  | "lrn_generated" => some (unit (generated (s a 0) (b a 1) (b a 2) (b a 3) (b a 4) (pairs a 5) (b a 6) (s a 7)
      (s a 8)))
  | "lrn_self_play" => some (unit (selfPlay (b a 0) (ss a 1) (n a 2) (n a 3) (b a 4) (b a 5) (b a 6) (b a 7) (b a 8)
      (s a 9)))
  | "lrn_global_policy" => some (unit (globalPolicy (s a 0)))
  | "lrn_tool" => some (unit (tool (b a 0) (b a 1) (ss a 2) (b a 3) (b a 4) (b a 5) (b a 6) (b a 7) (b a 8)))
  | "lrn_structural" => some (unit (structural (b a 0) (b a 1) (b a 2) (b a 3) (s a 4) (b a 5) (b a 6) (b a 7)))
  | "lrn_coevolution" => some (unit (coevolution (b a 0) (b a 1) (s a 2) (b a 3) (b a 4)))
  | "lrn_lane_run" => some (unit (laneRun (b a 0) (b a 1) (b a 2) (b a 3) (b a 4) (s a 5)))
  | "lrn_repair" => some (unit (repairCandidate (s a 0) (s a 1) (b a 2)))
  | "lrn_option" => some (unit (option (s a 0) (b a 1) (s a 2) (b a 3) (ns a 4) (b a 5)))
  | "lrn_prediction" => some (unit (prediction (s a 0) (s a 1) (b a 2) (b a 3) (s a 4)))
  | "lrn_agents" => some (unit (agents (b a 0) (s a 1) (b a 2) (b a 3)))
  | "lrn_route" => some (unit (route (s a 0) (b a 1) (s a 2) (b a 3)))
  | "lrn_math_policy" => some (unit (mathPolicy (s a 0) (b a 1) (b a 2) (s a 3) (b a 4) (s a 5)))
  | "lrn_explore" => some (unit (explore (b a 0) (b a 1) (b a 2) (b a 3) (b a 4)))
  | "lrn_disagreement" => some (unit (disagreement (ss a 0) (ss a 1) (b a 2)))
  | "lrn_certificates" => some (unit (certificateAlgorithms (b a 0) (ss a 1) (n a 2) (b a 3) (b a 4)))
  | _ => none

/-! ## Chapter 84 -/

def identificationOf : String → Option Coherence.Identification
  | "identified" => some .identified
  | "not-identified" => some .notIdentified
  | "unsupported" => some .unsupported
  | _ => none

open GaiMua.Coherence in
def route84? (p : Json) : Option Json :=
  let a := args p
  match str p "judgment" with
  | "dcc_section" => some (unit (section_ (b a 0) (b a 1) (s a 2) (b a 3) (b a 4)))
  | "dcc_evidence" => some (unit (evidence (ss a 0) (b a 1) (b a 2)))
  | "dcc_witness" => some (unit (witness (s a 0) (s a 1) (ss a 2) (s a 3) (b a 4)))
  | "dcc_treaty" => some (unit (treaty (b a 0) (n a 1) (n a 2) (b a 3) (b a 4) (b a 5) (b a 6) (b a 7) (b a 8)))
  | "dcc_taint" => some (unit (taint (ss a 0) (ss a 1) (b a 2) (b a 3) (b a 4)))
  | "dcc_triple" => some (unit (triple (s a 0) (b a 1) (b a 2) (n a 3) (n a 4)))
  | "dcc_obstruction" => some (unit (obstruction (s a 0) (s a 1) (b a 2) (s a 3)))
  | "dcc_gluing" => some (unit (gluing (s a 0) (b a 1) (b a 2)))
  | "dcc_effectivity" => some (shown (effectivity (b a 0) (ss a 1) (s a 2) (s a 3)))
  | "dcc_refinement" => some (unit (refinement (b a 0) (b a 1) (b a 2) (b a 3) (b a 4) (b a 5) (s a 6) (b a 7)))
  | "dcc_bundle" => some (unit (bundle (s a 0) (b a 1) (b a 2) (b a 3) (b a 4) (b a 5) (b a 6) (b a 7)))
  | "dcc_update" => some (unit (update (b a 0) (b a 1) (b a 2) (ss a 3)))
  | "dcc_consolidation" => some (unit (consolidation (ss a 0) (b a 1) (b a 2)))
  | "dcc_distillate" => some (unit (distillate (b a 0) (b a 1) (b a 2) (b a 3) (b a 4)))
  | "dcc_transfer" => some (unit (transfer (b a 0) (b a 1) (b a 2) (s a 3) (b a 4)))
  | "dcc_regression" => some (unit (regression (b a 0) (b a 1) (b a 2) (b a 3) (s a 4)))
  | "dcc_causal" => some (match identificationOf (s a 1) with
      | some i => unit (causal (ss a 0) i (b a 2) (s a 3))
      | none => malformed "identification")
  | "dcc_off_policy" => some (unit (offPolicy (b a 0) (b a 1) (b a 2) (b a 3) (b a 4) (s a 5)))
  | "dcc_attribution" => some (unit (attribution (b a 0) (b a 1) (b a 2) (b a 3)))
  | "dcc_delayed" => some (unit (delayed (b a 0) (s a 1) (b a 2) (b a 3)))
  | "dcc_system_replay" => some (unit (systemReplay (b a 0) (s a 1)))
  | _ => none

/-! ## Chapter 85 -/

def readinessOf : String → Option Promotion.Readiness
  | "ready-in-scope" => some .readyInScope
  | "not-ready" => some .notReady
  | "indeterminate" => some .indeterminate
  | _ => none

def decisionOf : String → Option Promotion.Decision
  | "authorize-once" => some .authorizeOnce
  | "deny" => some .deny
  | "require-more-evidence" => some .requireMoreEvidence
  | "expired" => some .expired
  | "abstain" => some .abstain
  | _ => none

open GaiMua.Promotion in
def route85? (p : Json) : Option Json :=
  let a := args p
  match str p "judgment" with
  | "pro_dossier" => some (unit (dossier (s a 0) (b a 1) (b a 2) (b a 3) (ss a 4)))
  | "pro_readiness" => some (match readinessOf (s a 3) with
      | some r => shown (readiness (b a 0) (s a 1) (ss a 2) r (b a 4))
      | none => malformed "readiness")
  | "pro_plan" => some (unit (plan (s a 0) (b a 1) (b a 2) (b a 3)))
  | "pro_shadow" => some (unit (shadow (ss a 0) (ss a 1)))
  | "pro_canary" => some (unit (canary (s a 0) (ss a 1) (b a 2) (b a 3)))
  | "pro_gates" => some (unit (gateCheck (ss a 0) (s a 1) (b a 2) (b a 3) (b a 4) (b a 5) (b a 6)))
  | "pro_benefit" => some (unit (benefit (b a 0) (ss a 1)))
  | "pro_operations" => some (unit (operations (b a 0) (ss a 1) (b a 2)))
  | "pro_signature" => some (unit (signature (ss a 0) (b a 1) (ss a 2) (s a 3)))
  | "pro_nonce" => some (shown (nonce (b a 0) (b a 1) (b a 2) (b a 3)))
  | "pro_decide" => some (match decisionOf (s a 5) with
      | some d => shown (decide_ (b a 0) (b a 1) (b a 2) (b a 3) (ss a 4) d)
      | none => malformed "decision")
  | "pro_commit" => some (unit (commit (ss a 0) (s a 1) (s a 2) (b a 3) (ss a 4)))
  | "pro_outcome" => some (unit (outcomeClaim (s a 0) (b a 1) (ss a 2)))
  | "pro_root_change" => some (unit (rootChange (ss a 0) (b a 1) (ss a 2) (n a 3)))
  | "pro_epoch" => some (unit (epochBinding (ss a 0) (ss a 1)))
  | "pro_ceremony" => some (unit (ceremony (n a 0) (b a 1) (b a 2)))
  | "pro_constitutional_rollback" => some (unit (constitutionalRollback (ss a 0) (b a 1) (b a 2) (n a 3)))
  | "pro_correction" => some (unit (correction (s a 0) (b a 1) (s a 2)))
  | "pro_closure" => some (unit (closure (b a 0) (ss a 1) (b a 2)))
  | "pro_counterfactual" => some (unit (counterfactual (b a 0) (s a 1) (ss a 2)))
  | "pro_distributed" => some (unit (distributed (ss a 0) (ss a 1) (b a 2) (n a 3) (n a 4)))
  | "pro_benchmark" => some (unit (benchmark (b a 0) (b a 1) (ss a 2) (b a 3) (s a 4) (b a 5) (b a 6)))
  | "pro_resource" => some (unit (resource (s a 0) (b a 1) (b a 2) (b a 3) (s a 4)))
  | "pro_manifest" => some (unit (manifest (b a 0) (s a 1) (s a 2) (b a 3)))
  | "pro_delivery" => some (unit (delivery (s a 0) (s a 1) (b a 2) (b a 3) (b a 4)))
  | _ => none

def route? (p : Json) : Option Json :=
  (route80? p).orElse fun _ => (route81? p).orElse fun _ => (route82? p).orElse fun _ =>
    (route83? p).orElse fun _ => (route84? p).orElse fun _ => route85? p

def judgments : List String :=
  ["evc_act", "evc_envelope", "evc_independence", "evc_change_class", "evc_bound", "evc_discharge", "evc_masked",
   "evc_improvement", "evc_clock_change", "evc_clock_export", "evc_terminate", "evc_use_contract", "evc_run",
   "evc_algorithm_effect", "evc_coverage",
   "mec_passport", "mec_context_ref", "mec_register", "mec_protocol", "mec_subject", "mec_kernel_on",
   "mec_observation", "mec_belief", "mec_history", "mec_curriculum", "mec_credit", "mec_mask", "mec_policy_support",
   "mec_rank", "mec_admissible", "mec_compare", "mec_port", "mec_lineage", "mec_readiness", "mec_morphism",
   "mec_family", "mec_snapshot", "mec_generate", "mec_campaign",
   "rwd_coordinates", "rwd_ground", "rwd_version", "rwd_aggregate", "rwd_numeric", "rwd_evaluate", "rwd_dominates",
   "rwd_front", "rwd_scalarize", "rwd_policy", "rwd_tie", "rwd_global_claim", "rwd_defences", "rwd_source",
   "lrn_frontier", "lrn_task", "lrn_generated", "lrn_self_play", "lrn_global_policy", "lrn_tool", "lrn_structural",
   "lrn_coevolution", "lrn_lane_run", "lrn_repair", "lrn_option", "lrn_prediction", "lrn_agents", "lrn_route",
   "lrn_math_policy", "lrn_explore", "lrn_disagreement", "lrn_certificates",
   "dcc_section", "dcc_evidence", "dcc_witness", "dcc_treaty", "dcc_taint", "dcc_triple", "dcc_obstruction",
   "dcc_gluing", "dcc_effectivity", "dcc_refinement", "dcc_bundle", "dcc_update", "dcc_consolidation",
   "dcc_distillate", "dcc_transfer", "dcc_regression", "dcc_causal", "dcc_off_policy", "dcc_attribution",
   "dcc_delayed", "dcc_system_replay",
   "pro_dossier", "pro_readiness", "pro_plan", "pro_shadow", "pro_canary", "pro_gates", "pro_benefit",
   "pro_operations", "pro_signature", "pro_nonce", "pro_decide", "pro_commit", "pro_outcome", "pro_root_change",
   "pro_epoch", "pro_ceremony", "pro_constitutional_rollback", "pro_correction", "pro_closure", "pro_counterfactual",
   "pro_distributed", "pro_benchmark", "pro_resource", "pro_manifest", "pro_delivery"]

end GaiMua.JudgeEvolution
