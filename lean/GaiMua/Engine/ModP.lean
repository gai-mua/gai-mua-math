import GaiMua.Core.Math.Galois

/-!
# Elimination modulo p (ring R2: search, not trusted)

The inverse of a square matrix over `ℤ/p`, by Gauss–Jordan on `[M | I]` with pivots inverted by `a^(p−2)`. The
result is a candidate only: `GaiMua.Galois.checkEtale` multiplies it back and accepts it exactly when the product is
the identity. Recursion is by fuel.
-/

namespace GaiMua.Engine.ModP

def powMod (a e p : Nat) : Nat := (List.range e).foldl (fun acc _ => (acc * a) % p) (1 % p)

def invMod (a p : Nat) : Nat := powMod (a % p) (p - 2) p

def get (M : List (List Nat)) (i j : Nat) : Nat := (M.getD i []).getD j 0

/-- Gauss–Jordan on the rows of `[M | I]` (width `2n`); `none` when a column has no pivot. -/
def inverse (p n : Nat) (M : List (List Nat)) : Option (List (List Nat)) :=
  let aug := (List.range n).map fun i => (List.range n).map (get M i · % p) ++
    (List.range n).map fun j => if i == j then 1 else 0
  let res := (List.range n).foldl (fun (acc : Option (List (List Nat))) col => acc.bind fun A =>
    match ((List.range n).filter (· ≥ col)).find? (fun i => get A i col != 0) with
    | none => none
    | some i =>
      let A1 := (A.set i (A.getD col [])).set col (A.getD i [])
      let inv := invMod (get A1 col col) p
      let pr := (A1.getD col []).map fun v => (v * inv) % p
      some (A1.zipIdx.map fun (row, k) =>
        if k == col then pr else
          let f := row.getD col 0
          (row.zip pr).map fun (x, y) => (x + (p - (f * y) % p)) % p)) (some aug)
  res.map fun A => A.map (·.drop n)

end GaiMua.Engine.ModP
