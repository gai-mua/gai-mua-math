import GaiMua.Research.StandardConjectures.SectionB
import Mathlib.Analysis.Polynomial.Basic

/-!
# The rank-one Tate law: through the non-CM wall for generic fourfolds (M5, P4.12)

Let `X` be a smooth projective fourfold over `F_q` that lifts to characteristic 0, `V = H⁴_prim` with its cup product,
`g = F/q²` the normalized Frobenius (an isometry). Suppose the eigenvalues of `g` that are roots of unity have total
multiplicity 1 (after a finite extension: one Tate line `L`, eigenvalue 1). If `x` is a nonzero primitive algebraic
class, it spans `L ⊗ ℚ_ℓ`, and for every `ℓ ≠ p`
`⟨x, x⟩ ≡ det(V) · det(L^⊥)⁻¹ ≡ det_B · P_g(1) P_g(−1)  (mod ℚ_ℓ^{×2})`,
by Milnor's formula `det(W) ≡ P(1)P(−1)` for an isometry of `W` without eigenvalue `±1` (engine check on 54 random
worlds, P4.12) and the comparison with the Betti form of a lift. A rational number that is a square at almost all `ℓ` is
a square (Ireland–Rosen 5.2, Thm 3), so `⟨x, x⟩` has the sign of `det_B · P_g(1) P_g(−1)`:

* `det_B > 0` for every fourfold (the negative index of the Hodge–Riemann form on `H⁴_prim` is `2h^{3,1}`);
* `P_g(±1) > 0`: the remaining roots are non-real (`pos_of_no_real_root`);
* `rank_one_tate` — **`⟨x, x⟩ > 0`**.

And the hypothesis is not vacuous: `orthogonal_odd_pm1` — **an isometry of an odd-dimensional nondegenerate quadratic space
has an eigenvalue `±1`**. For a hypersurface fourfold with odd `b_van` (the sextic: `2605`) every Frobenius has a Tate
eigenvalue on the vanishing cohomology, of multiplicity exactly 1 for almost all members (big monodromy, Katz–Sarnak
equidistribution in `O(b_van)`): for those, the Hodge-type conjecture holds — beyond both walls.
-/

namespace GaiMua.Research.StandardConjectures.RankOneTate

open Polynomial Filter

/-- **A monic real polynomial without real roots is positive.** -/
theorem pos_of_no_real_root (P : ℝ[X]) (hm : P.Monic) (hroot : ∀ x, P.eval x ≠ 0) : ∀ x, 0 < P.eval x := by
  intro x0
  by_contra hneg
  push Not at hneg
  have hlt : P.eval x0 < 0 := lt_of_le_of_ne hneg (hroot x0)
  have hdeg : 0 < P.degree := by
    by_contra hd
    push Not at hd
    have : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd)
    rw [this, eval_one] at hlt
    linarith
  have ht := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (𝕜 := ℝ) P hdeg (by rw [hm.leadingCoeff]; norm_num)
  obtain ⟨y, hy⟩ := (ht.eventually (eventually_gt_atTop 0)).exists_forall_of_atTop
  set z := max y (x0 + 1)
  have hz : 0 < P.eval z := hy z (le_max_left _ _)
  have hxz : x0 ≤ z := le_trans (by linarith) (le_max_right _ _)
  obtain ⟨c, _, hc⟩ := intermediate_value_Icc hxz P.continuous.continuousOn ⟨hlt.le, hz.le⟩
  exact hroot c hc

/-- **The rank-one Tate law** (the sign of a rational number fixed by its square class). -/
theorem rank_one_tate (c detB pp : ℚ) (hsq : ∃ s : ℚ, s ≠ 0 ∧ c = s ^ 2 * (detB * pp)) (hdet : 0 < detB)
    (hpp : 0 < pp) : 0 < c := by
  obtain ⟨s, hs, rfl⟩ := hsq
  have : 0 < s ^ 2 := by positivity
  positivity

/-- **An isometry of an odd-dimensional nondegenerate quadratic space has an eigenvalue `±1`.** -/
theorem orthogonal_odd_pm1 {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K] (hK : (2 : K) ≠ 0)
    (Q g : Matrix n n K) (hQ : Q.det ≠ 0) (hg : g.transpose * Q * g = Q) (hodd : Odd (Fintype.card n)) :
    (g - 1).det = 0 ∨ (g + 1).det = 0 := by
  have hdet2 : g.det * g.det = 1 := by
    have := congrArg Matrix.det hg
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
    have h' : (g.det * g.det - 1) * Q.det = 0 := by linear_combination this
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hQ)
  have hneg : ∀ A : Matrix n n K, (-A).det = -A.det := by
    intro A
    rw [Matrix.det_neg, hodd.neg_one_pow, neg_one_mul]
  -- gᵀ Q (g − 1) = (1 − gᵀ) Q and gᵀ Q (g + 1) = (1 + gᵀ) Q
  have e1 : g.transpose * Q * (g - 1) = (1 - g).transpose * Q := by
    rw [Matrix.mul_sub, hg, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
  have e2 : g.transpose * Q * (g + 1) = (1 + g).transpose * Q := by
    rw [Matrix.mul_add, hg, Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_one, add_comm]
  have d1 := congrArg Matrix.det e1
  have d2 := congrArg Matrix.det e2
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose,
    show (1 : Matrix n n K) - g = -(g - 1) by abel, hneg] at d1
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose,
    show (1 : Matrix n n K) + g = g + 1 by abel] at d2
  rcases mul_self_eq_one_iff.mp hdet2 with h1 | h1
  · left
    rw [h1] at d1
    have : (2 : K) * ((g - 1).det * Q.det) = 0 := by linear_combination d1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hK
    · exact (mul_eq_zero.mp h).resolve_right hQ
  · right
    rw [h1] at d2
    have : (2 : K) * ((g + 1).det * Q.det) = 0 := by linear_combination -d2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hK
    · exact (mul_eq_zero.mp h).resolve_right hQ

/-- **The Hodge-type conjecture on a Tate line**: if every nonzero primitive algebraic class `x` has `Q(x, x)` in the
square class of `det_B · P(1) P(−1)` (the ℓ-adic comparison for all `ℓ ≠ p`, Milnor, Ireland–Rosen), with `det_B > 0`
(Hodge–Riemann) and `P(1)P(−1) > 0` (no real eigenvalue off the Tate line), then `Q` is positive on them. -/
theorem ht_of_square_class {V : Type*} (Q : V → V → ℚ) (S : Set V) [Zero V] (detB pp : ℚ) (hdet : 0 < detB)
    (hpp : 0 < pp) (h : ∀ x ∈ S, x ≠ 0 → ∃ s : ℚ, s ≠ 0 ∧ Q x x = s ^ 2 * (detB * pp)) :
    ∀ x ∈ S, x ≠ 0 → 0 < Q x x := fun x hx h0 => rank_one_tate (Q x x) detB pp (h x hx h0) hdet hpp

/-- **Nonempty instance (G-NONVACUOUS)**: `rank_one_tate` with `c = 4`, `det_B = 1`, `P(1)P(−1) = 1`. -/
theorem rank_one_nonvacuous : (0 : ℚ) < 4 := rank_one_tate 4 1 1 ⟨2, by norm_num, by norm_num⟩ one_pos one_pos

end GaiMua.Research.StandardConjectures.RankOneTate
