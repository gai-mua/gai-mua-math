module

public import GaiMua.Core.Method.Portfolio
public import GaiMua.Core.Method.Toy

/-!
# The two summits of M5: their worlds and their paradigm portfolios (M4-9; M4-PLAN §5; D41, D46)

Both summits are statements about algebraic cycles of codimension 2 on a variety of dimension 4. Each is declared as a
world with the portfolio of routes M5 opens on it: the three historical paradigms of the Weil conjectures — positivity
(Weil to Grothendieck, the main route), the auxiliary polynomial (Stepanov–Bombieri) and amplification with monodromy
(Deligne) — each with its typed gaps. The kernel judges each portfolio admissible (`portfolioOk`): at least two live
routes with different skeletons, every live route at least the floor share, the whole budget not exceeded.

* **The arithmetic summit** (`arithmetic`): characteristic `p`, a smooth projective fourfold, the Hodge-type standard
  conjecture on codimension-2 cycles. The positivity route's gap is the positive form on primitive classes — an object
  the paradigm requires, which on an abelian fourfold Ancona obtains from local data through a product formula (the
  rank-2 core is `GaiMua.Base.Hilbert.rank2_determined`).
* **The geometric summit** (`geometric`): characteristic `0`, a fourfold, the Lefschetz standard conjecture B in
  codimension 2. The local-to-global route's gap is a correspondence realizing `Λ` — an object; amplification's gap is
  a monodromy statement — an ingredient (`GaiMua.Base.WeilCohomology.kleiman_polynomial` is the reduction the route
  would close).

Every route is unfilled and live: no theorem here says any summit is reached, and no route is declared unfillable.
-/

@[expose] public section

namespace GaiMua.Method.Summits

open GaiMua.Method

/-- The worlds of the two summits. -/
def worlds : List World := [
  ⟨"fourfold-char-p", .target,
    "a smooth projective fourfold over a finite field, codimension-2 cycles modulo homological equivalence"⟩,
  ⟨"fourfold-char-0", .target,
    "a smooth projective complex fourfold, codimension-2 cycles and the Lefschetz operator"⟩]

/-- A gap of the paradigm's object, and a gap of a proof ingredient. -/
abbrev obj : Option GapKind := some .missingParadigmObject
abbrev ing : Option GapKind := some .missingProofIngredient

/-- The arithmetic summit: three paradigms, positivity the main route. -/
def arithmetic : Portfolio := ⟨"Hodge-type standard conjecture, codimension 2, characteristic p", [
  ⟨"positivity.binary-form", "fourfold-char-p", [("positive-form", obj)], none, 1 / 2⟩,
  ⟨"aux-function.linear", "fourfold-char-p", [("auxiliary", ing), ("vanishing", ing)], none, 1 / 4⟩,
  ⟨"amplify.tensor-power", "fourfold-char-p", [("multiplicative-quantity", ing)], none, 1 / 4⟩], 1 / 5⟩

/-- The geometric summit: local to global (descent of `Λ` from known pieces), amplification, positivity. -/
def geometric : Portfolio := ⟨"Lefschetz standard conjecture B, codimension 2, characteristic 0", [
  ⟨"local-global.descent", "fourfold-char-0", [("gluing", obj)], none, 1 / 2⟩,
  ⟨"amplify.tensor-power", "fourfold-char-0", [("multiplicative-quantity", ing)], none, 1 / 4⟩,
  ⟨"positivity.binary-form", "fourfold-char-0", [("positive-form", obj)], none, 1 / 4⟩], 1 / 5⟩

/-- **Both portfolios are admissible**, every route live and unfilled. -/
@[gaimua_req "GM-MCL-017"]
theorem portfolios_ok :
    portfolioOk arithmetic = true ∧ portfolioOk geometric = true ∧
    arithmetic.live.length = 3 ∧ geometric.live.length = 3 ∧
    (arithmetic.routes ++ geometric.routes).all (fun r => !r.gaps.isEmpty) = true := by
  decide +kernel

end GaiMua.Method.Summits
