import GaiMua.Research.StandardConjectures.RankOneTate
import GaiMua.Research.StandardConjectures.Window

/-!
# The corank-one law: liftable classes plus one Tate line (M5, P4.13)

Let `X` be a smooth projective fourfold over `F_q` with a lift to `W(F_q)`, `L ⊂ H⁴_prim ⊗ ℚ_ℓ` the Tate space (after a
finite extension) and `Z` the space of primitive algebraic classes (numerical, `ℚ`-coefficients). Suppose `L` contains a
subspace of codimension `≤ 1` spanned by classes `A ⊂ Z` that lift to Hodge classes on the lift (e.g. products of liftable
divisors). Then either `Z = A`, positive by Hodge–Riemann on the lift (`NRing.hodge_of_classwise_lift`), or `Z` spans `L`;
in the second case the discriminant of `⟨ , ⟩|_Z` is, as in `RankOneTate`, in the square class of
`det_B · P(1) P(−1) > 0`, i.e. its negative index is even, and `Z` is positive on the hyperplane `A`:

* `corank_one_posDef` — **a nondegenerate form, positive on a subspace of codimension `≤ 1`, with even negative index, is
  positive definite** (from `Window.window_posDef`: `s₋ ≤ 1` and even give `s₋ = 0`).

So the Hodge-type conjecture holds in codimension 2 for every liftable fourfold whose Tate space on `H⁴_prim` has corank `≤ 1`
over its liftable algebraic classes. For a family with big monodromy on the complement of the liftable part this covers
almost every member over a large finite field when the complement has odd rank (Tate rank `1`), and the members with
`det g = +1` when it has even rank (Tate rank `0`). Correction (2026-11-25, plan v9 C0): the members of even rank with
`det g = −1` have Tate rank `2` (eigenvalues `+1` and `−1`); they are covered by `SpinorTate.type11_tate`. Corank `≥ 2` needs the Hilbert
symbol at `p` (Ancona–Marmora's window: corank `≤ 3` with `4 ∣ s₋`) — the exact reach of local data.
-/

namespace GaiMua.Research.StandardConjectures.CorankOne

open QuadraticMap

variable {𝕜 M : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M] [Module 𝕜 M]
  [FiniteDimensional 𝕜 M]

/-- **The corank-one law.** -/
theorem corank_one_posDef (Q : QuadraticForm 𝕜 M) (hrad : Q.radical = ⊥) (W : Submodule 𝕜 M)
    (hW : ∀ x ∈ W, x ≠ 0 → 0 < Q x) (hcodim : Module.finrank 𝕜 M ≤ Module.finrank 𝕜 W + 1)
    (heven : Even (sigNeg Q)) : Q.PosDef := by
  have hle := Window.sigNeg_le_codim Q W fun x hx => by
    by_cases h0 : x = 0
    · simp [h0]
    · exact (hW x hx h0).le
  have h0 : sigNeg Q = 0 := by
    obtain ⟨k, hk⟩ := heven
    omega
  exact Window.window_posDef Q hrad W hW (by omega) (by rw [h0]; exact dvd_zero 4)

/-- **Nonempty instance (G-NONVACUOUS)**: the hypotheses hold for the zero form on the zero space. -/
theorem corank_nonvacuous : (0 : QuadraticForm ℚ (Fin 0 → ℚ)).PosDef := by
  intro x hx
  exact absurd (Subsingleton.elim x 0) hx

end GaiMua.Research.StandardConjectures.CorankOne
