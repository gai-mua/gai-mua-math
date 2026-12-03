module

public import Mathlib.Algebra.Lie.Sl2

/-!
# The Lefschetz decomposition in an `sl₂`-representation (M4-9, the M5 base)

The algebraic core of the hard Lefschetz theorem and of Kleiman's reduction of the standard conjectures: a
finite-dimensional representation of `sl₂` in characteristic zero, with `h` the degree operator, `f` the Lefschetz
operator `L` and `e` its dual `Λ`. On it, from Mathlib's theory of primitive vectors (`Mathlib.Algebra.Lie.Sl2`):

* `weight_nat` — a primitive vector (killed by `Λ`, an eigenvector of `h`) has a natural-number weight `n`;
* `lefschetz_iso` — the powers `L⁰ m, …, Lⁿ m` are nonzero and `Lⁿ⁺¹ m = 0`: the string of a primitive vector of
  weight `n` has length exactly `n + 1` (the hard Lefschetz statement on one string);
* `lambda_L` — on the string, `Λ L^{i+1} m = (i + 1)(n − i) L^i m`: `Λ` inverts `L` up to the nonzero scalars
  `(i + 1)(n − i)`, `i < n`, which is what makes `Λ` a polynomial in `L` on each primitive string (the operator whose
  algebraicity is the Lefschetz standard conjecture B).

The world of a cohomology theory in which `L` is an operator of this kind is the M5 summits' declared structure; this
module states only the representation theory.
-/

@[expose] public section

namespace GaiMua.Base.Lefschetz

open LieModule Module

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M] {h e f : L}

/-- **The weight of a primitive vector is a natural number.** -/
theorem weight_nat [IsNoetherian R M] [IsTorsionFree R M] [IsDomain R] [CharZero R] {t : IsSl2Triple h e f} {m : M}
    {μ : R} (P : t.HasPrimitiveVectorWith m μ) : ∃ n : ℕ, μ = n :=
  P.exists_nat

/-- **Hard Lefschetz on a primitive string.** -/
theorem lefschetz_iso [IsNoetherian R M] [IsTorsionFree R M] [IsDomain R] [CharZero R] {t : IsSl2Triple h e f}
    {m : M} {n : ℕ} (P : t.HasPrimitiveVectorWith m (n : R)) :
    (∀ i ≤ n, ((toEnd R L M f) ^ i) m ≠ 0) ∧ ((toEnd R L M f) ^ (n + 1)) m = 0 :=
  ⟨fun _ hi => P.pow_toEnd_f_ne_zero_of_eq_nat rfl hi, P.pow_toEnd_f_eq_zero_of_eq_nat rfl⟩

/-- **`Λ` inverts `L` on the string, up to the scalars `(i + 1)(n − i)`.** -/
theorem lambda_L {t : IsSl2Triple h e f} {m : M} {μ : R} (P : t.HasPrimitiveVectorWith m μ) (i : ℕ) :
    ⁅e, ((toEnd R L M f) ^ (i + 1)) m⁆ = ((i + 1) * (μ - i)) • ((toEnd R L M f) ^ i) m :=
  P.lie_e_pow_succ_toEnd_f i

/-- **The scalars are nonzero below the top of the string.** -/
theorem scalar_ne_zero [IsDomain R] [CharZero R] {n i : ℕ} (hi : i < n) : ((i + 1 : R) * ((n : R) - i)) ≠ 0 := by
  refine mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero i) ?_
  rw [sub_ne_zero]
  exact_mod_cast hi.ne'

end GaiMua.Base.Lefschetz
