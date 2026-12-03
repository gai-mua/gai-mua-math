import GaiMua.Engine.LinAlg
import GaiMua.Core.Method.Optimize

/-!
# An exact solver for small linear programs (ring R2; E2)

Minimise `c · x` subject to `A x ≤ b` over ℚ, for the few parameters of a method's cost: every choice of `n` rows
(`n` the number of parameters) is solved exactly as a square system, the solutions that satisfy every row are the
vertices, and a vertex of least value is returned with multipliers solving `Σ yᵢ aᵢ = −c` on its rows. Nothing here
is trusted: ring R1 checks the point (`feasible`) and the multipliers (`dualOk`), and a vertex whose multipliers are
not nonnegative is passed over. The enumeration is exponential in `n`; the ledgers of M2.6 have two or three
parameters.
-/

namespace GaiMua.Method.LP

open LinAlg

/-- The `k`-element sublists of a list, in order. -/
def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _, [] => []
  | k + 1, a :: as => (choose k as).map (a :: ·) ++ choose (k + 1) as

/-- Multipliers on the rows `S`, extended by zero to every row. -/
def spread (m : Nat) (S : List Nat) (yS : Vec) : Vec :=
  (List.range m).map fun i => match S.idxOf? i with
    | some k => yS.getD k 0
    | none => 0

/-- A vertex of least value with a dual certificate, if one is found. -/
def solve (A : Mat) (b c : Vec) : Option (Vec × Vec) :=
  let n := c.length
  let negc := c.map (- ·)
  let verts := (choose n (List.range A.length)).filterMap fun S =>
    let As := S.map (A.getD · [])
    let bs := S.map (b.getD · 0)
    match Engine.LinAlg.solve As bs n with
    | some x =>
      if feasible A b c x then
        match Engine.LinAlg.solve (Engine.LinAlg.transpose As n) negc S.length with
        | some yS =>
          let y := spread A.length S yS
          if dualOk A b c y then some (x, y) else none
        | none => none
      else none
    | none => none
  verts.foldl (fun best v => match best with
    | none => some v
    | some w => if dot c v.1 < dot c w.1 then some v else some w) none

end GaiMua.Method.LP
