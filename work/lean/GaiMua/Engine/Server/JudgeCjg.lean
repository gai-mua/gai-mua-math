import GaiMua.Engine.Server.Judge
import GaiMua.Engine.Server.JudgeTopos
import GaiMua.Core.Discovery.Conjecture

/-!
# The `judge` routes of Chapter 75: conjecture generation (`cjg_*`)

* `cjg_obstruction`: an obstruction offered as input, against the locked target (`validateObstruction`).
* `cjg_infer`: a claim drawn from the failure that produced a candidate (`inferFromFailure`).
* `cjg_candidate`: a generated candidate against the authorised scope (`screenCandidate`).
* `cjg_falsifiers`: the falsifier set of a candidate (`compileFalsifiers`).
* `cjg_outcomes`: the outcomes a candidate met, folded by `applyOutcome`, and the reading drawn from them
  (`readOutcomes`); the standing returned is the kernel's.
* `cjg_seal`: the sealed package (`sealPackage`), with its three fixed fields.
* `cjg_promote`, `cjg_novelty`, `cjg_path`: the promotion chain, the novelty outcome, a path through
  `SM-CONJECTURE-GENERATION`.
-/

namespace GaiMua.JudgeCjg

open GaiMua.Judge GaiMua.JudgeTopos GaiMua.Conjecture GaiMua.Check GaiMua.Identity

def fld (p : Json) (k : String) : Json := (p.get? k).getD .null
def strsOf (j : Json) : List String := (arrOf j).filterMap fun | .str s => some s | _ => none

def ofJ {α : Type} (r : J α) (ok : α → Json) : Json :=
  match r with
  | .ok a => ok a
  | .error e => reject e.code e.field e.detail

def obsOf (j : Json) : ObstructionIn :=
  ⟨str j "target", str j "operation", strsOf (fld j "objects"), str j "environment", str j "witness", str j "kind",
    str j "force", bool j "faithful", str j "semantics_digest"⟩

def candOf (j : Json) : Candidate :=
  ⟨str j "derivation", bool j "reported_supported", bool j "completeness",
    (arrOf (fld j "implications")).map (fun i => (str i "direction", strsOf (fld i "falsifiers"))),
    str j "transform", strsOf (fld j "scope"), str j "formal", str j "obligation", bool j "dispatched"⟩

def falsOf (j : Json) : Falsifier :=
  ⟨str j "class", str j "bound", str j "checker", str j "faithfulness", str j "semantics"⟩

def outcomeOf : String → Option Conjecture.Outcome
  | "replayed-refutation" => some .replayedRefutation
  | "refutation-candidate" => some .refutationCandidate
  | "no-refutation-within-bound" => some .noRefutationWithinBound
  | "unfaithful-model" => some .unfaithfulModel
  | "unknown" => some .unknown
  | "timeout" => some .timeout
  | _ => none

def outcomeJ : Conjecture.Outcome → Json
  | .replayedRefutation => .str "replayed-refutation"
  | .refutationCandidate => .str "refutation-candidate"
  | .noRefutationWithinBound => .str "no-refutation-within-bound"
  | .unfaithfulModel => .str "unfaithful-model"
  | .unknown => .str "unknown"
  | .timeout => .str "timeout"

def stateOf : String → Option S
  | "SCHEMA_VALIDATED" => some .schemaValidated | "TARGET_LOCKED" => some .targetLocked
  | "CORPUS_SNAPSHOTS_VALIDATED" => some .corpusValidated | "BUDGET_VALIDATED" => some .budgetValidated
  | "OBSTRUCTIONS_REPLAYED" => some .obstructionsReplayed | "IMMEDIATE_FALSIFICATION" => some .immediateFalsification
  | "NO_ADMISSIBLE_OBSTRUCTION" => some .noAdmissibleObstruction | "SIGNATURES_NORMALIZED" => some .signaturesNormalized
  | "CANDIDATES_GENERATED" => some .candidatesGenerated | "SCOPE_SCREENED" => some .scopeScreened
  | "ELABORATION_SCREENED" => some .elaborationScreened | "FALSIFIERS_COMPILED" => some .falsifiersCompiled
  | "CHEAP_FALSIFIERS_RUN" => some .cheapFalsifiersRun | "DUPLICATES_ANALYSED" => some .duplicatesAnalysed
  | "RANKED_FOR_INVESTIGATION" => some .ranked | "PACKAGE_SEALED" => some .sealed
  | "BUDGET_EXHAUSTED" => some .budgetExhausted | "ESCALATION_REQUIRED" => some .escalation
  | _ => none

def outcomes (p : Json) : Json :=
  match (strsOf (fld p "outcomes")).mapM outcomeOf with
  | none => reject "F-CJG-UNTYPED-OBSTRUCTION" "outcomes" "every outcome is one of the six of §75.3.1"
  | some os =>
    let u := os.foldl applyOutcome ⟨.live, nat p "rank", []⟩
    ofJ (readOutcomes u (str p "reading")) fun _ => value (.obj [
      ("standing", .str (if u.standing == .live then "live" else "removed")), ("rank", .int u.rank),
      ("outcomes", .arr (u.outcomes.map outcomeJ)),
      ("reading", .str "only a replayed refutation defeats; absences of refutation do not accumulate")])

def sealJ (p : Json) : Json :=
  let un := (fld p "unexamined") |> natOf
  match (strsOf (fld p "partial_outcomes")).mapM outcomeOf with
  | none => reject "F-CJG-UNTYPED-OBSTRUCTION" "partial_outcomes" "every outcome is one of the six of §75.3.1"
  | some os =>
    ofJ (sealPackage (bool p "exhausted") (str p "exhausted_stage") un os (p.getStr? "proof_receipt"))
      fun k => value (.obj [("status", .str k.status), ("proof_receipt_ref", .null),
        ("promotion_eligible", .bool k.promotionEligible), ("exhausted", .bool k.exhausted),
        ("unexamined", match k.unexamined with | some n => .int n | none => .null),
        ("partial_outcomes", .arr (k.partialOutcomes.map outcomeJ))])

def noveltyJ (p : Json) : Json :=
  ofJ (novelty (p.getStr? "exact_duplicate") (p.getStr? "potential_equivalent") (bool p "coverage_complete")
    (bool p "claim_new")) fun
      | .duplicate => value (.obj [("novelty", .str "duplicate")])
      | .obligation q => value (.obj [("novelty", .str "obligation"), ("equivalence_with", .str q)])
      | .open_ => value (.obj [("novelty", .str "open")])

def route? (p : Json) : Option Json :=
  match str p "judgment" with
  | "cjg_obstruction" => some (ofJ (validateObstruction (str p "locked_target") (obsOf (fld p "obstruction")))
      fun _ => value (.obj [("class", .str "obstruction-accepted")]))
  | "cjg_infer" => some (ofJ (inferFromFailure (str p "claim")) fun _ => success)
  | "cjg_candidate" => some (ofJ (screenCandidate (strsOf (fld p "authorised")) (candOf (fld p "candidate")))
      fun _ => value (.obj [("class", .str "candidate-screened")]))
  | "cjg_falsifiers" => some (ofJ (compileFalsifiers (strsOf (fld p "applicable")) ((arrOf (fld p "falsifiers")).map falsOf))
      fun _ => value (.obj [("class", .str "falsifiers-compiled")]))
  | "cjg_outcomes" => some (outcomes p)
  | "cjg_status" => some (ofJ (statusFrom (str p "ground")) fun _ => success)
  | "cjg_seal" => some (sealJ p)
  | "cjg_promote" => some (ofJ (promote (strsOf (fld p "links")) (strsOf (fld p "substitutes")))
      fun _ => value (.obj [("class", .str "promotion-chain-complete")]))
  | "cjg_novelty" => some (noveltyJ p)
  | "cjg_path" => some (match (strsOf (fld p "path")).mapM stateOf with
      | none => reject "F-GAT-TRANSITION-UNNAMED" "path" "a state is not a state of SM-CONJECTURE-GENERATION"
      | some ss => ofJ (path ss) fun _ => success)
  | _ => none

def judgments : List String :=
  ["cjg_obstruction", "cjg_infer", "cjg_candidate", "cjg_falsifiers", "cjg_outcomes", "cjg_status", "cjg_seal",
   "cjg_promote", "cjg_novelty", "cjg_path"]

end GaiMua.JudgeCjg
