module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import GaiMua.Core.Method.Families.Positivity

/-!
# The positivity converters (E4): theorems that turn a sign into a bound

Each converter is a theorem and a role it can fill: the stand-in of the forcing inequality of the positivity
skeleton (`GaiMua.Method.Positivity`), or of the multiplicative bound of the amplification skeleton. They are listed,
with the converters that enter as literature inputs (E10), in `GaiMua.Core.Method.Catalogue`.

* `castelnuovo_toy` — a binary form `g q r² + (q + 1 − N) r s + g s²` nonnegative on the integer points of the span
  of the graph of Frobenius and the diagonal forces `(q + 1 − N)² ≤ 4 g² q`: Weil's bound from the Castelnuovo–Severi
  positivity (the positivity itself is the literature input; this is the forcing step, proved).
* `gram_inner` — the Gram form of two vectors of a real inner product space is nonnegative, so
  `⟪x, y⟫² ≤ ‖x‖² ‖y‖²`, by the same skeleton.
* `nonneg_coeff_modulus` — a polynomial with nonnegative coefficients has `|f(z)| ≤ f(|z|)`: the finite core of
  Pringsheim's theorem (the whole theorem, on the singularity at the radius, is a literature input).
* `dirichlet_poly_modulus`, `dirichlet_poly_antitone` — a Dirichlet polynomial with nonnegative coefficients is
  largest on the real axis, `|Σ aₙ n^{−s}| ≤ Σ aₙ n^{−Re s}`, and decreasing there: the finite truncation of Landau's
  theorem (the theorem itself, on the singularity at the abscissa, is a literature input).
-/

@[expose] public section

open Finset Complex

namespace GaiMua.Method.Converters

/-- **Castelnuovo–Severi, the forcing step.** -/
@[gaimua_req "GM-MCL-013"]
theorem castelnuovo_toy (g q N : ℤ) (h : ∀ r s : ℤ, 0 ≤ g * q * r * r + (q + 1 - N) * r * s + g * s * s) :
    (q + 1 - N) ^ 2 ≤ 4 * g ^ 2 * q := by
  have := Positivity.sound (R := ℤ) ⟨g * q, q + 1 - N, g, q + 1 - N⟩ (certified2.2 ⟨fun r s => h r s, rfl⟩)
  nlinarith [this]

/-- **Gram positivity**: Cauchy–Schwarz in a real inner product space, from the positivity skeleton. -/
@[gaimua_req "GM-MCL-013"]
theorem gram_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
    (inner ℝ x y) ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have hform : Positivity.c0 (⟨‖x‖ ^ 2, 2 * inner ℝ x y, ‖y‖ ^ 2, 2 * inner ℝ x y⟩ : Positivity.Inst ℝ) := by
    intro r s
    have h := real_inner_self_nonneg (x := r • x + s • y)
    simp only [Positivity.form]
    rw [real_inner_add_add_self, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at h
    nlinarith [h]
  have := Positivity.sound (R := ℝ) _ (certified2.2 ⟨hform, rfl⟩)
  nlinarith [this]

/-- **Nonnegative coefficients: the modulus is largest on the positive axis** (finite core of Pringsheim). -/
@[gaimua_req "GM-MCL-013"]
theorem nonneg_coeff_modulus (a : ℕ → ℝ) (n : ℕ) (ha : ∀ k, 0 ≤ a k) (z : ℂ) :
    ‖∑ k ∈ range n, (a k : ℂ) * z ^ k‖ ≤ ∑ k ∈ range n, a k * ‖z‖ ^ k := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (ha k)]

/-- **A Dirichlet polynomial with nonnegative coefficients is largest on the real axis** (finite Landau). -/
@[gaimua_req "GM-MCL-013"]
theorem dirichlet_poly_modulus (a : ℕ → ℝ) (n : ℕ) (ha : ∀ k, 0 ≤ a k) (s : ℂ) :
    ‖∑ k ∈ range n, (a (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (-s)‖ ≤
      ∑ k ∈ range n, a (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-s.re) := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha _), norm_natCast_cpow_of_pos (by omega), neg_re]

/-- **On the real axis it decreases** (finite Landau). -/
@[gaimua_req "GM-MCL-013"]
theorem dirichlet_poly_antitone (a : ℕ → ℝ) (n : ℕ) (ha : ∀ k, 0 ≤ a k) {σ τ : ℝ} (h : σ ≤ τ) :
    ∑ k ∈ range n, a (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-τ) ≤ ∑ k ∈ range n, a (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (ha _)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k) (by linarith)

end GaiMua.Method.Converters
