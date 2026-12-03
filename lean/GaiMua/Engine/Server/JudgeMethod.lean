import GaiMua.Engine.Server.JudgeContracts
import GaiMua.Engine.Method.LP

/-!
# The `judge` method for the method calculus: parameter optimisation and the exponent ledger (E2, E3)

* `method_optimize` — minimise `c · x` subject to `A x ≤ b` over ℚ: the solver of ring R2 proposes a point and
  multipliers (or the request supplies them); ring R1 accepts them only as a feasible point with a dual certificate of
  the same value (`optimal_sound`), and otherwise the outcome is `Unknown` or a rejection.
* `method_ledger` — decide an exponent ledger (parameters with form and source, rows with step and remedy, objective,
  target): the target reached at a certified optimum, or a barrier located at the binding steps with its size and the
  remedies registered for them (`assess`, `assess_barrier_sound`).

Rationals are written as integers or as `[numerator, denominator]`.
-/

namespace GaiMua.JudgeMethod

open Judge LinAlg

def ratOf? (j : Json) : Option Rat := JudgeContracts.ratOf? j
def ratJ (q : Rat) : Json := JudgeMath.ratJ q

def vecOf? (j : Json) : Option Vec := match j with
  | .arr xs => xs.mapM ratOf?
  | _ => none

def matOf? (j : Json) : Option Mat := match j with
  | .arr rs => rs.mapM vecOf?
  | _ => none

def vecJ (v : Vec) : Json := .arr (v.map ratJ)

def certificates (p : Json) (A : Mat) (b c : Vec) : Option (Vec × Vec) :=
  match (p.get? "point").bind vecOf?, (p.get? "multipliers").bind vecOf? with
  | some x, some y => some (x, y)
  | _, _ => Method.LP.solve A b c

def unknown (why : String) : Json := .obj [("tag", .str "Unknown"), ("reason", .str why)]

def optimize (p : Json) : Json :=
  match (p.get? "rows").bind matOf?, (p.get? "bounds").bind vecOf?, (p.get? "objective").bind vecOf? with
  | some A, some b, some c =>
    if !Method.shaped A b c then reject "F-MCL-LEDGER-ENTRY-MALFORMED" "rows" "one bound per row, one coefficient per parameter"
    else match certificates p A b c with
    | none => unknown "the solver of ring R2 found no vertex with a dual certificate"
    | some (x, y) =>
      if Method.feasible A b c x && Method.dualOk A b c y && dot c x == Method.lowerBound b y then
        .obj [("tag", .str "Success"), ("value", .obj [("point", vecJ x), ("multipliers", vecJ y),
          ("value", ratJ (dot c x)), ("decided_by", .str "GaiMua.Method.optimal_sound (ring R1)")])]
      else reject "F-MCL-LP-CERTIFICATE-INVALID" "multipliers" "the point and multipliers are not an optimality certificate"
  | _, _, _ => reject "F-MCL-LEDGER-ENTRY-MALFORMED" "rows" "rows, bounds and objective are required, as rationals"

def paramOf? (j : Json) : Option Method.Param := do
  pure ⟨← j.getStr? "name", ← j.getStr? "form", ← j.getStr? "source"⟩

def rowOf? (j : Json) : Option Method.Row := do
  pure ⟨← j.getStr? "step", ← (j.get? "coeffs").bind vecOf?, ← (j.get? "bound").bind ratOf?,
    (j.getStr? "remedy").getD "none"⟩

def ledgerOf? (j : Json) : Option Method.Ledger := do
  let ps ← (j.getArr? "params").bind fun xs => xs.mapM paramOf?
  let rs ← (j.getArr? "rows").bind fun xs => xs.mapM rowOf?
  pure ⟨ps, rs, ← (j.get? "objective").bind vecOf?, ← (j.get? "target").bind ratOf?⟩

def ledger (p : Json) : Json :=
  match (p.get? "ledger").bind ledgerOf? with
  | none => reject "F-MCL-LEDGER-ENTRY-MALFORMED" "ledger" "params, rows (step, coeffs, bound), objective and target"
  | some L =>
    match certificates p L.A L.b L.objective with
    | none => unknown "the solver of ring R2 found no vertex with a dual certificate"
    | some (x, y) =>
      match Method.assess L x y with
      | .error (code, why) => reject code "ledger" why
      | .ok (.reached x v) => .obj [("tag", .str "Success"), ("value", .obj [("verdict", .str "reached"),
          ("point", vecJ x), ("value", ratJ v), ("multipliers", vecJ y),
          ("parameters", .arr (L.params.map fun q => .str q.name))])]
      | .ok (.barrier bd gap st rm) => .obj [("tag", .str "Success"), ("value", .obj [("verdict", .str "barrier"),
          ("bound", ratJ bd), ("target", ratJ L.target), ("gap", ratJ gap), ("steps", .arr (st.map .str)),
          ("remedies", .arr (rm.map .str)), ("multipliers", vecJ y),
          ("obstruction", .obj [("position", .arr (st.map .str)), ("size", ratJ gap),
            ("does_not_establish", .str "anything about another cost model")])])]

def route? (p : Json) : Option Json :=
  match str p "judgment" with
  | "method_optimize" => some (optimize p)
  | "method_ledger" => some (ledger p)
  | _ => none

def judgments : List String := ["method_optimize", "method_ledger"]

def route (p : Json) : Json := (route? p).getD (JudgeContracts.route p)

end GaiMua.JudgeMethod
