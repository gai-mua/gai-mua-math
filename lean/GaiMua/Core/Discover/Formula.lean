module

public import GaiMua.Req

/-!
# The propositional formulas of a world's logic and their geometric fragment (M4-2)

The syntax of `GaiMua.Discover.LogicSpec` (`Logic`, which needs Mathlib for its semantics in Heyting algebras),
kept apart so that the kernel service, which does not link Mathlib (H6), can decide the logical form of a
conclusion before a transport (`judge logic_form`; `geometric_transport` is the theorem the test serves).
-/

@[expose] public section

namespace GaiMua.Discover

/-- Propositional formulas over atoms `0, 1, …`. -/
inductive PForm where
  | atom (i : Nat)
  | top
  | bot
  | conj (a b : PForm)
  | disj (a b : PForm)
  | impl (a b : PForm)
  deriving DecidableEq, Repr

namespace PForm

def neg (a : PForm) : PForm := .impl a .bot

/-- The geometric fragment: `⊤`, `⊥`, `∧`, `∨` and atoms. -/
def geometric : PForm → Bool
  | .atom _ | .top | .bot => true
  | .conj a b | .disj a b => a.geometric && b.geometric
  | .impl _ _ => false

end PForm

end GaiMua.Discover
