import GaiMua.Engine.Server.Judge
import GaiMua.Engine.Server.JudgeTopos
import GaiMua.Core.Discovery.Cycle

/-!
# The `judge` routes of Chapter 73: a turn, a closure, a succession (`dcy_*`; Chapter 55 is `JudgeCycle`)

* `dcy_turn`: a `CycleTurn` — its opening, the path it took through `SM-GMUS-RISING-SEA` or `SM-GMLS-RISING-SEA`, its
  plan versions and budgets, the disposition and how it is reported, its residuals and non-equivalences, and the
  status of the originating obstruction — judged by `GaiMua.Cycle`; the first refusal, or the accepted turn.
* `dcy_closure`: a `CampaignClosure` — terminals, the seven representation fields, the gain judgment and the ground
  of any conclusion.
* `dcy_succession`: a `SuccessionEdge` — the predecessor before and after, the successor's methods and declared
  difference, the child's route, identity and inheritance.
* `dcy_role`: one action of one role of §73.5.
-/

namespace GaiMua.JudgeDcy

open GaiMua.Judge GaiMua.JudgeTopos GaiMua.Cycle GaiMua.Check GaiMua.Identity

def fld (p : Json) (k : String) : Json := (p.get? k).getD .null
def strsOf (j : Json) : List String := (arrOf j).filterMap fun | .str s => some s | _ => none

def uOf : String → Option U
  | "OBSTRUCTION_REGISTERED" => some .obstructionRegistered | "EXTENSION_PROPOSED" => some .extensionProposed
  | "WORLD_SPECIFIED" => some .worldSpecified | "PROBE_PLANNED" => some .probePlanned | "RECEIVED" => some .received
  | "ROUTED" => some .routed | "LOCALIZED" => some .localized | "REALIZATION_PLANNED" => some .realizationPlanned
  | "EXECUTED" => some .executed | "COHERENCE_CHECKED" => some .coherenceChecked | "COMPUTED" => some .computed
  | "PARTIAL" => some .partial_ | "FAILED" => some .failed | "RECOVERY_ASSESSED" => some .recoveryAssessed
  | "TRANSPORT_EVALUATED" => some .transportEvaluated | "TRANSPORTED" => some .transported
  | "ELIGIBILITY_DOSSIER_ASSEMBLED" => some .dossierAssembled
  | "EXTERNAL_ELIGIBILITY_REQUESTED" => some .eligibilityRequested
  | _ => none

def openingOf (j : Json) : Opening :=
  match j.getStr? "kind" with
  | some "obstruction" => .obstruction ((j.getStr? "ref").getD "")
  | some "deficit" => .deficit ((j.getStr? "ref").getD "")
  | k => .signal (k.getD "unknown")

def originalOf (j : Json) : Original :=
  match j.getStr? "status" with
  | some "resolved" => .resolved (strsOf (fld j "evidence"))
  | some "unrecovered" => .unrecovered (strsOf (fld j "losses"))
  | _ => .unstatable

def nonEqOf (j : Json) : NonEq :=
  match j.getStr? "disposition" with
  | some "WITNESSED_NON_EQUIVALENCE" => .witnessed ((j.getStr? "witness").getD "") ((j.getStr? "criterion").getD "")
      ((j.getStr? "scope").getD "")
  | some "INVERSE_UNAVAILABLE" => .inverseUnavailable
  | _ => .undetermined

def ofJ {α : Type} (r : J α) (ok : α → Json) : Json :=
  match r with
  | .ok a => ok a
  | .error e => reject e.code e.field e.detail

def turn (p : Json) : J Unit := do
  openTurn (openingOf (fld p "input"))
  let states := strsOf (fld p "path")
  match states.mapM uOf with
  | none => refuse "F-GAT-TRANSITION-UNNAMED" "path" "a state of the path is not a state of SM-GMUS-RISING-SEA"
  | some us => uPath us
  let plans := (arrOf (fld p "plans")).map fun j => (⟨(j.getStr? "version").getD "", nat j "budget"⟩ : Plan)
  match plans with
  | first :: rest => rest.forM fun q => rebudget first q
  | [] => refuse "F-DCY-BUDGET-GROWN" "budget" "a turn fixes its budget before execution"
  let disp := str p "disposition"
  reportDisposition (str p "reported_as")
  if bool p "exhausted" then reportExhaustion (str p "reported_as") else pure ()
  carryForward (disp == "COMPUTED") (strsOf (fld p "residual_refs")) (strsOf (fld p "non_equivalence_refs"))
  (arrOf (fld p "non_equivalences")).forM fun j => nonEquivalence (nonEqOf j) ((j.getStr? "inferred").getD "")
  closeTurn (originalOf (fld p "original_obstruction_status"))

def closure (p : Json) : J Unit := do
  let terms := (objOf (fld p "terminals")).map fun (g, v) => (g, match v with | .str s => s | _ => "")
  closeCampaign (strsOf (fld p "frontier")) terms (strsOf (fld p "representation")) (bool p "reported_as_result")
  let g := fld p "gain_judgment"
  gainJudgment (bool g "no_measurable_gain") (str g "benchmark") (str g "scope") (str g "evidence")
  (strsOf (fld p "conclusion_grounds")).forM conclude

def genOf (j : Json) : Generation :=
  ⟨str j "id", str j "digest", str j "route", strsOf (fld j "methods"), strsOf (fld j "identity")⟩

def succession (p : Json) : J Unit := do
  propose (genOf (fld p "before")) (genOf (fld p "after")) (strsOf (fld p "successor_methods")) (str p "difference")
  if bool p "admitted" then admitChild (genOf (fld p "before")) (genOf (fld p "child")) (strsOf (fld p "inherited"))
  else pure ()
  (strsOf (fld p "running_actions")).forM generationAct

def route? (p : Json) : Option Json :=
  match str p "judgment" with
  | "dcy_turn" => some (ofJ (turn p) fun _ => value (.obj [("class", .str "turn-accepted"),
      ("reading", .str "the turn keeps the discipline of Chapter 73")]))
  | "dcy_closure" => some (ofJ (closure p) fun _ => value (.obj [("class", .str "closure-accepted"),
      ("reading", .str "closure is accounting, not theoremhood")]))
  | "dcy_succession" => some (ofJ (succession p) fun _ => value (.obj [("class", .str "succession-accepted")]))
  | "dcy_role" => some (ofJ (roleAct (str p "role") (str p "action")) fun _ => value (.obj [("class", .str "permitted")]))
  | "dcy_principals" => some (ofJ (principals (str p "proposer") (str p "executor") (str p "certifier")
      (str p "promoter") (str p "publisher")) fun _ => value (.obj [("class", .str "separated")]))
  | "dcy_negative_fact" =>
    let f := match str p "fact" with
      | "enlargement-necessary" => some NegativeFact.enlargementNecessary
      | "denotations-exist" => some .denotationsExist | "world-established" => some .worldEstablished
      | "bounded-unrestricted" => some .boundedUnrestricted | "transport-equivalence" => some .transportEquivalence
      | "eligibility-promotes" => some .eligibilityPromotes | _ => none
    some (match f with
      | some f => ofJ (negativeFact f) fun _ => success
      | none => reject "F-GAT-TRANSITION-UNNAMED" "fact" "not one of the six negative facts")
  | _ => none

def judgments : List String :=
  ["dcy_turn", "dcy_closure", "dcy_succession", "dcy_role", "dcy_principals", "dcy_negative_fact"]

end GaiMua.JudgeDcy
