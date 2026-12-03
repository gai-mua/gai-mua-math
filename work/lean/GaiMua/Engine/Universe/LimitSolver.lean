import GaiMua.Core.Universe.Limits

/-!
# The limit solver (ring R2)

Untrusted search for Problem 6: for each competitor cone over the diagram, the first arrow of the category that
satisfies the encoded constraints. Its output is a certificate and nothing more; whether the cone is a limit is
decided by `GaiMua.Universe.Limits.checkLimit` in ring R1, which re-derives the competitors itself, re-checks each
witness and runs the uniqueness check (`checkLimit_sound`).
-/

namespace GaiMua.Engine.LimitSolver

open Universe.Limits

def solve (C : Category.FinCat) (D : Diagram) (L : Nat) (π : List Nat) : Certificate :=
  (cones C D).filterMap fun (X, ls) =>
    ((arrowIds C).find? fun u => (encode L π X ls).all (Atom.sat C u)).map ((X, ls), ·)

/-- A competitor refuting the cone, if the search finds one: no mediating arrow, or two. -/
def refute (C : Category.FinCat) (D : Diagram) (L : Nat) (π : List Nat) : Option (Nat × List Nat) :=
  (cones C D).find? fun (X, ls) => (solutions C L π X ls).length != 1

end GaiMua.Engine.LimitSolver
