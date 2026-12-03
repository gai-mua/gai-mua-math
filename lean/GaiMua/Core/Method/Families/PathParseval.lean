module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import GaiMua.Req

/-!
# The path character sum and its Parseval bound (M4.5-2, item 3; Lemma 4 of the sign-only proof)

The sign-only proof of Deligne's bound counts the points of a hypersurface in a power `Uᵏ` whose equation couples only
consecutive factors through a bilinear form, `Σᵢ b(xᵢ, xᵢ₊₁)`. Detected by an additive character, the remainder is a
sum of path sums, and each coupling gains a square root by Parseval.

* `Orth` — an orthogonal kernel on a finite set `A` of size `N`: `Σ_y e(x, y)·conj e(x', y) = N·[x = x']`;
* `parseval` — for an orthogonal kernel, `Σ_y |Σ_x f(x) e(x, y)|² = N · Σ_x |f(x)|²`;
* `path`, `path_bound` — the path sum with `m + 1` points and weights `|tᵢ| ≤ T`:
  `|Σ_y path_m(y)|² ≤ T^{2(m+1)} · N^{m+2}`, that is `|·| ≤ T^{m+1} N^{(m+2)/2}`, against the trivial `T^{m+1} N^{m+1}`;
* `char_orth` — the kernel `ψ(h·β(x, y))` of a nontrivial additive character `ψ` of a finite field `E`, `h ≠ 0`, and a
  bilinear form `β` on a finite-dimensional `E`-space nondegenerate on the left, is orthogonal;
* `dot_nondegenerate`, `path_nonvacuous` — the dot product on `E^d` is such a form, so the bound applies (the
  hypotheses are satisfiable).
-/

@[expose] public section

namespace GaiMua.Method.PathParseval

open Finset ComplexConjugate

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- An orthogonal kernel on `A`. -/
def Orth (e : A → A → ℂ) : Prop :=
  ∀ x x', ∑ y, e x y * conj (e x' y) = if x = x' then (Fintype.card A : ℂ) else 0

theorem sq_norm_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Parseval for an orthogonal kernel.** -/
@[gaimua_req "GM-TGD-006"]
theorem parseval (e : A → A → ℂ) (he : Orth e) (f : A → ℂ) :
    ∑ y, ‖∑ x, f x * e x y‖ ^ 2 = Fintype.card A * ∑ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, sq_norm_eq]
  calc ∑ y, (∑ x, f x * e x y) * conj (∑ x, f x * e x y)
      = ∑ y, ∑ x, ∑ x', (f x * conj (f x')) * (e x y * conj (e x' y)) := by
        refine sum_congr rfl fun y _ => ?_
        rw [map_sum, sum_mul_sum]
        refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
        rw [map_mul]
        ring
    _ = ∑ x, ∑ x', (f x * conj (f x')) * ∑ y, e x y * conj (e x' y) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun x' _ => by rw [mul_sum]
    _ = ∑ x, (f x * conj (f x)) * (Fintype.card A : ℂ) := by
        refine sum_congr rfl fun x _ => ?_
        have hx := fun x' => he x x'
        simp only [hx, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    _ = (Fintype.card A : ℂ) * ∑ x, f x * conj (f x) := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring

/-- The path weights: `path 0 = t 0`, `path (m + 1) y = t (m + 1) y · Σ_x path m x · e(x, y)`. -/
def path (e : A → A → ℂ) (t : ℕ → A → ℂ) : ℕ → A → ℂ
  | 0 => t 0
  | m + 1 => fun y => t (m + 1) y * ∑ x, path e t m x * e x y

/-- The energy `Σ_x |f(x)|²`. -/
noncomputable def energy (f : A → ℂ) : ℝ := ∑ x, ‖f x‖ ^ 2

theorem energy_path (e : A → A → ℂ) (he : Orth e) (t : ℕ → A → ℂ) (T : ℝ) (ht : ∀ i y, ‖t i y‖ ≤ T) :
    ∀ m, energy (path e t m) ≤ (T ^ 2 * Fintype.card A) ^ (m + 1)
  | 0 => by
    simp only [energy, path, zero_add, pow_one]
    calc ∑ x, ‖t 0 x‖ ^ 2 ≤ ∑ _x : A, T ^ 2 :=
          sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (ht 0 x) 2
      _ = T ^ 2 * Fintype.card A := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  | m + 1 => by
    have ih := energy_path e he t T ht m
    have hp := parseval e he (path e t m)
    have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
    calc energy (path e t (m + 1))
        = ∑ y, ‖t (m + 1) y‖ ^ 2 * ‖∑ x, path e t m x * e x y‖ ^ 2 := by
          simp only [energy, path, norm_mul, mul_pow]
      _ ≤ ∑ y, T ^ 2 * ‖∑ x, path e t m x * e x y‖ ^ 2 :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (ht (m + 1) y) 2) (sq_nonneg _)
      _ = T ^ 2 * (Fintype.card A * energy (path e t m)) := by rw [← mul_sum, hp, energy]
      _ ≤ T ^ 2 * (Fintype.card A * (T ^ 2 * Fintype.card A) ^ (m + 1)) := by
          gcongr
      _ = (T ^ 2 * Fintype.card A) ^ (m + 1 + 1) := by ring

/-- **The path bound.** With `m + 1` points and `m` couplings, `|Σ_y path_m(y)|² ≤ T^{2(m+1)} N^{m+2}`. -/
@[gaimua_req "GM-TGD-006"]
theorem path_bound (e : A → A → ℂ) (he : Orth e) (t : ℕ → A → ℂ) (T : ℝ) (ht : ∀ i y, ‖t i y‖ ≤ T) (m : ℕ) :
    ‖∑ y, path e t m y‖ ^ 2 ≤ T ^ (2 * (m + 1)) * (Fintype.card A : ℝ) ^ (m + 2) := by
  have h1 : ‖∑ y, path e t m y‖ ^ 2 ≤ (∑ y, ‖path e t m y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  have h2 : (∑ y, ‖path e t m y‖) ^ 2 ≤ Fintype.card A * energy (path e t m) := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset A)) (f := fun y => ‖path e t m y‖)
    simpa [energy, card_univ] using this
  have h3 := energy_path e he t T ht m
  calc ‖∑ y, path e t m y‖ ^ 2 ≤ Fintype.card A * energy (path e t m) := h1.trans h2
    _ ≤ Fintype.card A * (T ^ 2 * Fintype.card A) ^ (m + 1) := by gcongr
    _ = T ^ (2 * (m + 1)) * (Fintype.card A : ℝ) ^ (m + 2) := by ring

/-! ## The kernel of a character of a finite field -/

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]

omit [Fintype E] in
/-- **A nonzero linear form averages a nontrivial character to zero.** -/
theorem sum_char_linear {V : Type*} [AddCommGroup V] [Module E V] [Fintype V] (ψ : AddChar E ℂ)
    (hψ : ∃ a, ψ a ≠ 1) (L : V →ₗ[E] E) (hL : L ≠ 0) : ∑ y, ψ (L y) = 0 := by
  obtain ⟨a, ha⟩ := hψ
  obtain ⟨y1, hy1⟩ : ∃ y, L y ≠ 0 := by
    by_contra h
    push Not at h
    exact hL (LinearMap.ext h)
  set y0 := (a / L y1) • y1
  have hy0 : L y0 = a := by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy1]
  have hshift : ∑ y, ψ (L y) = ψ a * ∑ y, ψ (L y) := by
    rw [mul_sum, ← Fintype.sum_equiv (Equiv.addLeft y0) (fun y => ψ (L (y0 + y))) (fun y => ψ (L y))
      (fun y => rfl)]
    refine sum_congr rfl fun y _ => ?_
    rw [map_add, hy0, AddChar.map_add_eq_mul]
  have h1 : (1 - ψ a) * ∑ y, ψ (L y) = 0 := by rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr (Ne.symm ha))

/-- **The character kernel is orthogonal.** -/
@[gaimua_req "GM-TGD-006"]
theorem char_orth {V : Type*} [AddCommGroup V] [Module E V] [Fintype V] [DecidableEq V] (ψ : AddChar E ℂ)
    (hψ : ∃ a, ψ a ≠ 1) (h : E) (hh : h ≠ 0) (β : V →ₗ[E] V →ₗ[E] E) (hβ : ∀ x, β x = 0 → x = 0) :
    Orth fun x y : V => ψ (h * β x y) := by
  intro x x'
  have e1 : ∀ y, ψ (h * β x y) * conj (ψ (h * β x' y)) = ψ ((h • β (x - x')) y) := by
    intro y
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, LinearMap.smul_apply, map_sub,
      LinearMap.sub_apply, smul_eq_mul]
    ring_nf
  simp only [e1]
  split_ifs with hx
  · subst hx
    simp
  · refine sum_char_linear ψ hψ _ fun h0 => hx ?_
    have : β (x - x') = 0 := by
      have := congrArg (h⁻¹ • ·) h0
      simpa [smul_smul, inv_mul_cancel₀ hh] using this
    exact sub_eq_zero.mp (hβ _ this)

/-- The dot product on `E^d`. -/
def dot (d : ℕ) : (Fin d → E) →ₗ[E] (Fin d → E) →ₗ[E] E :=
  LinearMap.mk₂ E (fun x y => ∑ i, x i * y i)
    (fun x x' y => by simp [add_mul, sum_add_distrib]) (fun c x y => by simp [mul_sum, mul_assoc])
    (fun x y y' => by simp [mul_add, sum_add_distrib]) (fun c x y => by simp [mul_sum, mul_left_comm])

omit [Fintype E] [DecidableEq E] in
theorem dot_nondegenerate (d : ℕ) : ∀ x : Fin d → E, dot d x = 0 → x = 0 := by
  intro x hx
  funext i
  have := LinearMap.congr_fun hx (Pi.single i 1)
  simpa [dot, Pi.single_apply] using this

/-- **The path bound for the dot-product character kernel on `E^d`** (the hypotheses of `path_bound` hold). -/
@[gaimua_req "GM-TGD-006"]
theorem path_nonvacuous (d : ℕ) (ψ : AddChar E ℂ) (hψ : ∃ a, ψ a ≠ 1) (h : E) (hh : h ≠ 0)
    (t : ℕ → (Fin d → E) → ℂ) (T : ℝ) (ht : ∀ i y, ‖t i y‖ ≤ T) (m : ℕ) :
    ‖∑ y, path (fun x y => ψ (h * dot d x y)) t m y‖ ^ 2 ≤
      T ^ (2 * (m + 1)) * ((Fintype.card E : ℝ) ^ d) ^ (m + 2) := by
  have := path_bound _ (char_orth ψ hψ h hh (dot d) (dot_nondegenerate d)) t T ht m
  simpa [Fintype.card_fun, Fintype.card_fin] using this

end GaiMua.Method.PathParseval
