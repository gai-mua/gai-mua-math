import GaiMua.Core.Kernel.PingPong

/-!
# The search for a projective ping-pong table over `ℚ_p` (ring R2)

Given the four letters, the engine scales each to an integer matrix by the least power of `p` that clears its
denominators, and grows the four sets mod `p` from the start vector to their least fixed point under the table
rule. Nothing here is trusted: `GaiMua.PingPong.checkTable` decides the result.
-/

namespace GaiMua.Engine.PingPong

open GaiMua.PingPong GaiMua.LinAlg

/-- The least `p^k`, `1 ≤ k ≤ 40`, with `p^k A` integral, and that integer matrix. -/
def scaleOf (p : Nat) (A : Mat) : Option (Int × IMat) :=
  (List.range 40).findSome? fun k =>
    let c : Int := (p : Int) ^ (k + 1)
    if A.all (·.all fun q => ((c : Rat) * q).den == 1) then
      some (c, A.map (·.map fun q => ((c : Rat) * q).num))
    else none

def insertNew (S : List IVec) (v : IVec) : List IVec := if S.contains v then S else S ++ [v]

/-- One round of the table rule. -/
def round (p : Int) (Ms : List IMat) (S : List (List IVec)) : List (List IVec) :=
  (List.range 4).map fun l =>
    (List.range 4).foldl (fun acc h => if h == inv l then acc else
      (S.getD h []).foldl (fun a s => insertNew a (red p (imulVec (Ms.getD l []) s))) acc) (S.getD l [])

/-- The least fixed point from the images of the start vector, within `fuel` rounds. -/
def sets (p : Int) (Ms : List IMat) (v0 : IVec) (fuel : Nat) : List (List IVec) :=
  let init := (List.range 4).map fun l => [red p (imulVec (Ms.getD l []) v0)]
  (List.range fuel).foldl (fun S _ => round p Ms S) init

/-- The witness for the four letters `G` at the prime `p` from the start vector `v0`, if the scaling exists. -/
def search (p : Nat) (G : List Mat) (v0 : IVec) (fuel : Nat) : Option Witness := do
  let sc ← G.mapM (scaleOf p)
  let Ms := sc.map (·.2)
  pure ⟨p, v0, Ms, sc.map (·.1), sets p Ms v0 fuel⟩

end GaiMua.Engine.PingPong
