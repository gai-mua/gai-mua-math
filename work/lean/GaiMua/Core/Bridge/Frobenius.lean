module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Ring
public import GaiMua.Req

/-!
# The cited theorems of the K2 event (Mathlib; audited with the library, not linked into the kernel service)

The K2 event computes, in the pair model of `𝔽_p[t]/(t² − d)`, that `t^p = −t`. Two theorems of Mathlib carry that
computation to every element: in characteristic `p` the Frobenius is additive (`add_pow_char`), and it fixes `𝔽_p`
(`ZMod.pow_card`). Together they give `frob_quadratic`: `(x + y t)^p = x − y t` whenever `x` and `y` are fixed and
`t^p = −t`; for odd `p` the fixed points of the Frobenius on the extension are exactly the elements with `y = 0`.
-/

@[expose] public section

namespace GaiMua.Bridge

/-- **Frobenius on the quadratic extension.** If `x^p = x`, `y^p = y` and `t^p = −t` in a commutative ring of
characteristic `p`, then `(x + y t)^p = x − y t`. -/
@[gaimua_req "GM-MTH-028" "GM-MTH-032"]
theorem frob_quadratic {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (x y t : R)
    (hx : x ^ p = x) (hy : y ^ p = y) (ht : t ^ p = -t) : (x + y * t) ^ p = x - y * t := by
  rw [add_pow_char, mul_pow, hx, hy, ht]
  ring

/-- The Frobenius fixes the prime field: `a^p = a` in `ZMod p`. -/
@[gaimua_req "GM-MTH-032"]
theorem frob_fixes_prime_field (p : ℕ) [Fact p.Prime] (a : ZMod p) : a ^ p = a := ZMod.pow_card a

end GaiMua.Bridge
