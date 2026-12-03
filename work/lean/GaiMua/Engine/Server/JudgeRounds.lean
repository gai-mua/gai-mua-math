import GaiMua.Engine.Server.JudgeMethod
import GaiMua.Core.Method.Portfolio
import GaiMua.Core.Method.Rounds
import GaiMua.Core.Method.Entries

/-!
# The `judge` method for E7 and E9: route states, portfolios, rounds

* `method_route` — the state a route may be given (`filled`, `unfilled`, `unfillable`); `unfillable` only with no-go
  evidence, every gap typed as a missing object of the paradigm or a missing ingredient of the proof.
* `method_portfolio` — whether the shares of a portfolio are admissible.
* `method_round` — a run of attempts within one round, from a registry; each certified attempt is admitted as an
  entry only with its receipt and a well-formed entry, each refusal kept as a residual; the outcome is the state after
  the run (budget, spent, the entries admitted, the residuals).
-/

namespace GaiMua.JudgeRounds

open Judge Method

def ratOf? (j : Json) : Option Rat := JudgeContracts.ratOf? j
def ratJ (q : Rat) : Json := JudgeMath.ratJ q

def gapOf (j : Json) : String × Option GapKind :=
  ((j.getStr? "role").getD "", (j.getStr? "kind").bind GapKind.ofTag?)

def noGoOf? (j : Json) : Option NoGo := do
  let k ← (j.getStr? "kind").bind CertKind.ofTag?
  pure ⟨k, (j.getStr? "reference").getD "", (j.getStr? "source").getD ""⟩

def routeOf (j : Json) : Route :=
  ⟨(j.getStr? "skeleton").getD "", (j.getStr? "world").getD "", ((j.getArr? "gaps").getD []).map gapOf,
    (j.get? "no_go").bind noGoOf?, ((j.get? "share").bind ratOf?).getD 0⟩

def stateOf? : String → Option RouteState
  | "filled" => some .filled
  | "unfilled" => some .unfilled
  | "unfillable" => some .unfillable
  | _ => none

def route (p : Json) : Json :=
  match (p.getStr? "state").bind stateOf? with
  | none => reject "F-MCL-ROUTE-STATE-REFUSED" "state" "filled, unfilled or unfillable"
  | some asked =>
    match Method.judge (routeOf ((p.get? "route").getD .null)) asked with
    | .ok s => .obj [("tag", .str "Success"), ("value", .obj [("state", .str s.tag)])]
    | .error (c, d) => reject c "route" d

def portfolio (p : Json) : Json :=
  let P : Portfolio := ⟨(p.getStr? "problem").getD "", ((p.getArr? "routes").getD []).map routeOf,
    ((p.get? "floor").bind ratOf?).getD 0⟩
  if portfolioOk P then
    .obj [("tag", .str "Success"), ("value", .obj [("live", .int P.live.length),
      ("skeletons_in_play", .arr ((P.live.map (·.skeleton)).eraseDups.map .str)), ("floor", ratJ P.floor)])]
  else if !P.routes.all gapKindsOk then reject "F-MCL-GAP-KIND-MISSING" "routes" "every gap must be typed"
  else reject "F-MCL-PORTFOLIO-INADMISSIBLE" "routes"
    "two live skeletons, every live route at or above the floor, and shares within the budget are required"

def entryOf? (j : Json) : Option Entry := do
  pure ⟨← j.getStr? "world", ← j.getStr? "skeleton", ← j.getStr? "role", (j.getStr? "stand_in").getD "",
    ← (j.getStr? "kind").bind CertKind.ofTag?, (j.getStr? "certificate").getD "",
    ((j.getArr? "profile").getD []).filterMap (fun | .str s => some s | _ => none), (j.getStr? "source").getD ""⟩

def attemptOf? (j : Json) : Option Attempt := do
  let label := (j.getStr? "label").getD ""
  let cost := (j.getInt? "cost").getD 0 |>.toNat
  match j.getStr? "result" with
  | some "certified" => pure ⟨label, cost, .certified ((j.getStr? "receipt").getD "") (← (j.get? "entry").bind entryOf?)⟩
  | some "refused" => pure ⟨label, cost, .refused ((j.getStr? "code").getD "") ((j.getStr? "residual").getD "")⟩
  | _ => none

def roundRun (p : Json) : Json :=
  match ((p.getArr? "attempts").getD []).mapM attemptOf? with
  | none => reject "F-MCL-ADMISSION-REFUSED" "attempts" "each attempt is certified (receipt, entry) or refused (residual)"
  | some as =>
    let s0 : RoundState := ⟨(p.getInt? "round").getD 0 |>.toNat, (p.getInt? "budget").getD 0 |>.toNat, 0,
      Entries.registry, ((p.getArr? "residuals").getD []).filterMap fun | .str s => some s | _ => none⟩
    match run Library.all s0 as with
    | .error (c, d) => reject c "attempts" d
    | .ok s => .obj [("tag", .str "Success"), ("value", .obj [("round", .int s.round), ("budget", .int s.budget),
        ("spent", .int s.spent), ("admitted", .arr ((s.registry.drop Entries.registry.length).map fun e =>
          .obj [("world", .str e.world), ("skeleton", .str e.skeleton), ("role", .str e.role),
            ("stand_in", .str e.standIn), ("kind", .str e.kind.tag), ("certificate", .str e.certificate),
            ("profile", .arr (e.profile.map .str)), ("source", .str e.source)])),
        ("residuals", .arr (s.residuals.map .str))])]

def route? (p : Json) : Option Json :=
  match str p "judgment" with
  | "method_route" => some (route p)
  | "method_portfolio" => some (portfolio p)
  | "method_round" => some (roundRun p)
  | _ => none

def judgments : List String := ["method_route", "method_portfolio", "method_round"]

def routeAll (p : Json) : Json := (route? p).getD (JudgeMethod.route p)

end GaiMua.JudgeRounds
