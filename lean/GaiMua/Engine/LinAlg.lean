import GaiMua.Core.Kernel.LinAlg

/-!
# Exact elimination over ℚ (ring R2: search, not trusted)

Reduced row echelon form, a particular solution, a null-space basis, and least squares by the normal equations.
Nothing here is trusted: every answer the engine returns is accepted or refused by a checker of
`GaiMua.LinAlg` (`checkHarmonic`, `checkProjection`), and an answer the checker refuses is reported as such.
Recursion is by fuel (the number of columns), never well-founded.
-/

namespace GaiMua.Engine.LinAlg

open GaiMua.LinAlg

def get (A : Mat) (i j : Nat) : Rat := (A.getD i []).getD j 0

def transpose (A : Mat) (n : Nat) : Mat := (List.range n).map fun j => A.map (·.getD j 0)

def matMul (A B : Mat) (n : Nat) : Mat :=
  let Bt := transpose B n
  A.map fun r => Bt.map (dot r)

/-- One elimination step on column `col` with the next pivot row `r`. -/
def step (A : Mat) (r col : Nat) : Mat × Bool :=
  match ((List.range A.length).filter (· ≥ r)).find? (fun i => get A i col != 0) with
  | none => (A, false)
  | some i =>
    let rowI := A.getD i []
    let A1 := (A.set i (A.getD r [])).set r rowI
    let p := get A1 r col
    let pr := (A1.getD r []).map (· / p)
    let A2 := A1.set r pr
    (A2.zipIdx.map fun (row, k) =>
      if k == r then row else
        let f := row.getD col 0
        if f == 0 then row else vsub row (smul f pr), true)

/-- Reduced row echelon form of `A` over its first `n` columns, with the pivot columns. -/
def rref (A : Mat) (n : Nat) : Mat × List Nat :=
  let (R, _, piv) := (List.range n).foldl (fun (acc : Mat × Nat × List Nat) col =>
    let (M, r, ps) := acc
    if r ≥ M.length then acc
    else match step M r col with
      | (M', true) => (M', r + 1, ps ++ [col])
      | (_, false) => acc) (A, 0, [])
  (R, piv)

/-- A solution of `A x = b` (`A` with `n` columns), or `none` when the system is inconsistent. -/
def solve (A : Mat) (b : Vec) (n : Nat) : Option Vec :=
  let aug := A.zipIdx.map fun (row, i) => row ++ [b.getD i 0]
  let (R, piv) := rref aug (n + 1)
  if piv.contains n then none
  else some ((List.range n).map fun j =>
    match piv.idxOf? j with
    | some k => get R k n
    | none => 0)

/-- A basis of the null space of `A` (`n` columns): one vector per free column. -/
def nullspace (A : Mat) (n : Nat) : List Vec :=
  let (R, piv) := rref A n
  ((List.range n).filter (fun j => !piv.contains j)).map fun f =>
    (List.range n).map fun j =>
      if j == f then 1 else
        match piv.idxOf? j with
        | some k => -(get R k f)
        | none => 0

/-- Least squares by the normal equations: `x` with `δᵀδ x = δᵀ b`, and the residual `h = b − δ x`. -/
def leastSquares (δ : Mat) (n : Nat) (b : Vec) : Option (Vec × Vec) := do
  let dt := transpose δ n
  let N := matMul dt δ n
  let rhs := mulVec dt b
  let x ← solve N rhs n
  pure (x, vsub b (mulVec δ x))

/-- The coefficients of the orthogonal projection of `x` onto the span of `ks`: `(KᵀK) c = Kᵀ x`. -/
def projectCoeffs (ks : List Vec) (x : Vec) : Option Vec :=
  let G := ks.map fun u => ks.map (dot u)
  solve G (ks.map (dot · x)) ks.length

end GaiMua.Engine.LinAlg
