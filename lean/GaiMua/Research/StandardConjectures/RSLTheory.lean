import GaiMua.Research.StandardConjectures.RSLKernel

/-!
# Theorems generated from the concepts of the wall data (M5, plan v14, campaign K2)

Campaign K1 computed Frobenius data on the invariant part of H⁴ of the Dwork sextic fourfolds (rank 5, h^{4,0} = 1).
At the wall points the Tate type is `(−1; +1, +1)`: a `−1` line `L` and a `+1` block `V⁺` of rank 2. The square classes
of the family were found constant along the family (engine, 62 data points). With the Wall–Milnor relations they
decide two things:
* the sign of `L`;
* the discriminant of `V⁺`, which is positive.
They leave **one bit**: whether the definite block `V⁺` is positive or negative.

* `binary_pd_of_det_pos` — a real symmetric `2 × 2` form with positive determinant and one positive value is positive
  definite.
* `bit_by_hasse` — the residual bit of a ternary form with positive discriminant equals the product of its finite
  Hasse invariants (Hilbert reciprocity).
* `ogus_hasse` — the Hasse invariant at `p` of `⟨u₁, p u₂, p u₃⟩` with `−u₂u₃` a non-residue is `−1`.
* `wall_m1p2` — **the wall-point law.** Let the Tate part be `L ⊕ V⁺`, orthogonal, with:
  - the square class of the `L`-value times a positive constant a square modulo every large prime;
  - the determinant of the `V⁺`-form times a positive constant likewise;
  - one positive value on `V⁺`.
  Then the form is positive on `L ⊕ V⁺`. The last hypothesis is the single residual bit.
-/

namespace GaiMua.Research.StandardConjectures.RSLTheory

open SpinorTate

/-- **A binary form with positive determinant and one positive value is positive definite.** -/
theorem binary_pd_of_det_pos (a b c : ℝ) (hdet : 0 < a * c - b ^ 2) (u0 v0 : ℝ)
    (hpos : 0 < a * u0 ^ 2 + 2 * b * u0 * v0 + c * v0 ^ 2) :
    ∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) → 0 < a * u ^ 2 + 2 * b * u * v + c * v ^ 2 := by
  have ha : a ≠ 0 := by
    intro h; rw [h] at hdet; nlinarith [sq_nonneg b]
  have hac : 0 < a * c := by nlinarith [sq_nonneg b]
  -- the sign of a: from the positive value
  have hapos : 0 < a := by
    rcases lt_or_gt_of_ne ha with h | h
    · exfalso
      have hc : c < 0 := by
        by_contra hc'; push Not at hc'; nlinarith
      -- a(a u² + 2buv + cv²) = (au + bv)² + (ac − b²)v² ≥ 0, so a·value ≥ 0 with a < 0 forces value ≤ 0
      have key : a * (a * u0 ^ 2 + 2 * b * u0 * v0 + c * v0 ^ 2) =
          (a * u0 + b * v0) ^ 2 + (a * c - b ^ 2) * v0 ^ 2 := by ring
      have : 0 ≤ a * (a * u0 ^ 2 + 2 * b * u0 * v0 + c * v0 ^ 2) := by
        rw [key]; positivity
      nlinarith
    · exact h
  intro u v huv
  have key : a * (a * u ^ 2 + 2 * b * u * v + c * v ^ 2) = (a * u + b * v) ^ 2 + (a * c - b ^ 2) * v ^ 2 := by ring
  have hpos' : 0 < a * (a * u ^ 2 + 2 * b * u * v + c * v ^ 2) := by
    rw [key]
    rcases huv with hu | hv
    · by_cases hv : v = 0
      · subst hv
        have : (a * u + b * 0) ^ 2 = (a * u) ^ 2 := by ring
        rw [this]
        have : 0 < (a * u) ^ 2 := by positivity
        nlinarith
      · have : 0 < (a * c - b ^ 2) * v ^ 2 := by positivity
        nlinarith [sq_nonneg (a * u + b * v)]
    · have : 0 < (a * c - b ^ 2) * v ^ 2 := by positivity
      nlinarith [sq_nonneg (a * u + b * v)]
  exact pos_of_mul_pos_right hpos' hapos.le

/-- **The wall-point law** for the Tate type `(ε; +1, +1)`. Coordinates: `z` on the line `L`, `(u, v)` on `V⁺`; the form
on the Tate part is `ℓ z² + (a u² + 2 b u v + c v²)`, orthogonal. -/
theorem wall_m1p2 (ℓv a b c : ℚ) (κ₁ κ₂ : ℚ) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (N : ℕ)
    (hL : ℓv ≠ 0 ∧ ∀ p : ℕ, N < p → p.Prime → IsSquare ((localInt (ℓv * κ₁) : ZMod p)))
    (hD : a * c - b ^ 2 ≠ 0 ∧ ∀ p : ℕ, N < p → p.Prime → IsSquare ((localInt ((a * c - b ^ 2) * κ₂) : ZMod p)))
    (u0 v0 : ℚ) (hbit : 0 < a * u0 ^ 2 + 2 * b * u0 * v0 + c * v0 ^ 2) :
    ∀ z u v : ℚ, (z ≠ 0 ∨ u ≠ 0 ∨ v ≠ 0) → 0 < ℓv * z ^ 2 + (a * u ^ 2 + 2 * b * u * v + c * v ^ 2) := by
  have hl : 0 < ℓv := sign_by_square_class ℓv κ₁ hL.1 hκ₁ N hL.2
  have hd : 0 < a * c - b ^ 2 := sign_by_square_class _ κ₂ hD.1 hκ₂ N hD.2
  have hbin := binary_pd_of_det_pos (a : ℝ) b c (by exact_mod_cast hd) u0 v0 (by exact_mod_cast hbit)
  intro z u v h
  have hq : 0 ≤ a * u ^ 2 + 2 * b * u * v + c * v ^ 2 := by
    by_cases huv : u ≠ 0 ∨ v ≠ 0
    · have := hbin u v (by exact_mod_cast huv)
      exact_mod_cast this.le
    · push Not at huv
      rw [huv.1, huv.2]; simp
  rcases h with hz | huv
  · have : 0 < ℓv * z ^ 2 := by positivity
    linarith
  · have := hbin u v (by rcases huv with h | h <;> [left; right] <;> exact_mod_cast h)
    have h2 : (0 : ℚ) < a * u ^ 2 + 2 * b * u * v + c * v ^ 2 := by exact_mod_cast this
    have : 0 ≤ ℓv * z ^ 2 := by positivity
    linarith

open GaiMua.Base.Hilbert in
/-- **The residual bit is a product of finite Hasse invariants** (cycle 2, the Newton world W11). For a rational
ternary form `⟨a₁, a₂, a₃⟩` with positive discriminant, positive definiteness is equivalent to the product, over a good
set of primes, of its Hasse invariants `(a₁, a₂)_p (a₁, a₃)_p (a₂, a₃)_p` being `1`. This is Hilbert reciprocity
(`product_formula`). So the bit at a wall point (the sign of the definite +1 block) is decided by finitely many local
symbols: the ℓ-adic ones and the one at `p`, which the slope-2 crystal of the Newton stratum carries. -/
theorem bit_by_hasse (a₁ a₂ a₃ : ℤ) (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (h₃ : a₃ ≠ 0) (hpos : 0 < a₁ * a₂ * a₃)
    (S : Finset ℕ) (g₁₂ : Good S a₁ a₂) (g₁₃ : Good S a₁ a₃) (g₂₃ : Good S a₂ a₃) :
    (0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃) ↔
      ∏ p ∈ S, (GaiMua.Attack.hilbert a₁ a₂ p * GaiMua.Attack.hilbert a₁ a₃ p * GaiMua.Attack.hilbert a₂ a₃ p) = 1 := by
  have key : ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → Good S a b → ∏ p ∈ S, GaiMua.Attack.hilbert a b p = hInf a b := by
    intro a b ha hb hg
    have hpf := product_formula ha hb hg
    unfold prodS at hpf
    have hsq : hInf a b * hInf a b = 1 := by unfold hInf; split_ifs <;> norm_num
    calc ∏ p ∈ S, GaiMua.Attack.hilbert a b p
        = hInf a b * (hInf a b * ∏ p ∈ S, GaiMua.Attack.hilbert a b p) := by rw [← mul_assoc, hsq, one_mul]
      _ = hInf a b := by rw [hpf, mul_one]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, key a₁ a₂ h₁ h₂ g₁₂, key a₁ a₃ h₁ h₃ g₁₃,
    key a₂ a₃ h₂ h₃ g₂₃]
  unfold hInf
  rcases lt_or_gt_of_ne h₁ with n₁ | p₁ <;> rcases lt_or_gt_of_ne h₂ with n₂ | p₂ <;>
    rcases lt_or_gt_of_ne h₃ with n₃ | p₃
  · exfalso; nlinarith [mul_pos_of_neg_of_neg n₁ n₂]
  · simp [n₁, n₂, not_lt.mpr p₃.le, not_lt.mpr n₁.le]
  · simp [n₁, n₃, not_lt.mpr p₂.le, not_lt.mpr n₁.le]
  · exfalso; nlinarith [mul_pos p₂ p₃]
  · simp [n₂, n₃, not_lt.mpr p₁.le, not_lt.mpr n₂.le]
  · exfalso; nlinarith [mul_pos p₁ p₃]
  · exfalso; nlinarith [mul_pos p₁ p₂]
  · simp [p₁, p₂, p₃, not_lt.mpr p₁.le, not_lt.mpr p₂.le, not_lt.mpr p₃.le]

open GaiMua.Base.Hilbert in
/-- **G-NONVACUOUS** for `bit_by_hasse`: the form `⟨1, 1, 1⟩`, `S = {2}`. -/
theorem bit_nonvacuous :
    ∏ p ∈ ({2} : Finset ℕ), (GaiMua.Attack.hilbert 1 1 p * GaiMua.Attack.hilbert 1 1 p *
      GaiMua.Attack.hilbert 1 1 p) = 1 := by
  have hg : Good {2} 1 1 := by
    refine ⟨by simp [Nat.prime_two], by simp, ?_, ?_⟩ <;>
    · intro p hp hd
      exfalso
      have := Int.eq_one_of_dvd_one (by positivity) hd
      exact hp.one_lt.ne' (by exact_mod_cast this)
  exact (bit_by_hasse 1 1 1 one_ne_zero one_ne_zero one_ne_zero (by norm_num) {2} hg hg hg).mp
    ⟨one_pos, one_pos, one_pos⟩

open GaiMua.Base.Hilbert in
/-- `(−1 / p) = (−1)^{p/2}` (Euler), as integers. -/
theorem leg_neg_one (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) : legendreSym p (-1) = (-1) ^ (p / 2) := by
  have h3 : Fact (2 < p) := ⟨by have := hp.out.two_le; omega⟩
  have he := legendreSym.eq_pow p (-1)
  have hne : ((-1 : ℤ) : ZMod p) ≠ 0 := by simp
  rcases legendreSym.eq_one_or_neg_one p hne with h | h <;>
    rcases neg_one_pow_eq_or ℤ (p / 2) with k | k
  · rw [h, k]
  · exfalso; rw [h] at he; push_cast at he
    have kz := congrArg (Int.cast : ℤ → ZMod p) k; push_cast at kz
    rw [kz] at he
    exact ZMod.neg_one_ne_one he.symm
  · exfalso; rw [h] at he; push_cast at he
    have kz := congrArg (Int.cast : ℤ → ZMod p) k; push_cast at kz
    rw [kz] at he
    exact ZMod.neg_one_ne_one he
  · rw [h, k]

open GaiMua.Base.Hilbert in
/-- **The Ogus-type local symbol** (plan v15, the crystal world W12). At an odd prime `p`, the ternary form
`⟨u₁, p u₂, p u₃⟩` with unit `uᵢ` and `−u₂u₃` a non-square mod `p` has Hasse invariant `−1`. That is the shape of the
Tate module of a rank-3 K3-type crystal with Artin-type invariant σ = 1 and a non-neutral `T^∨/T` (Ogus). -/
theorem ogus_hasse (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (u₁ u₂ u₃ : ℤ) (h₁ : ¬ (p : ℤ) ∣ u₁)
    (h₂ : ¬ (p : ℤ) ∣ u₂) (h₃ : ¬ (p : ℤ) ∣ u₃) (hns : ¬ IsSquare (((-u₂ * u₃ : ℤ)) : ZMod p)) :
    GaiMua.Attack.hilbert u₁ (p * u₂) p * GaiMua.Attack.hilbert u₁ (p * u₃) p *
      GaiMua.Attack.hilbert (p * u₂) (p * u₃) p = -1 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have nz : ∀ u : ℤ, ¬ (p : ℤ) ∣ u → u ≠ 0 := fun u hu h => hu (h ▸ dvd_zero _)
  have s0 : ∀ u : ℤ, ¬ (p : ℤ) ∣ u → GaiMua.Attack.splitP p u = (0, u) := fun u hu => by
    have := splitP_of p hp.out (α := 0) hu
    simpa using this
  have s1 : ∀ u : ℤ, ¬ (p : ℤ) ∣ u → GaiMua.Attack.splitP p ((p : ℤ) * u) = (1, u) := fun u hu => by
    have := splitP_of p hp.out (α := 1) hu
    simpa using this
  rw [hilbert_odd p hp2 _ _ (nz _ h₁) (mul_ne_zero hp0 (nz _ h₂)),
    hilbert_odd p hp2 _ _ (nz _ h₁) (mul_ne_zero hp0 (nz _ h₃)),
    hilbert_odd p hp2 _ _ (mul_ne_zero hp0 (nz _ h₂)) (mul_ne_zero hp0 (nz _ h₃))]
  unfold hOdd
  rw [s0 u₁ h₁, s1 u₂ h₂, s1 u₃ h₃]
  simp only [zero_mul, mul_zero, pow_zero, one_mul, pow_one, mul_one]
  have hsq := legendreSym_sq p h₁
  have hm : legendreSym p (-u₂ * u₃) = -1 := (legendreSym.eq_neg_one_iff p).mpr hns
  rw [show (-u₂ * u₃) = (-1) * (u₂ * u₃) by ring, legendreSym.mul, legendreSym.mul, leg_neg_one p hp2] at hm
  calc legendreSym p u₁ * legendreSym p u₁ * ((-1) ^ (p / 2) * legendreSym p u₂ * legendreSym p u₃)
      = (legendreSym p u₁ * legendreSym p u₁) * ((-1) ^ (p / 2) * (legendreSym p u₂ * legendreSym p u₃)) := by ring
    _ = -1 := by rw [hsq, one_mul, hm]

/-- **G-NONVACUOUS**: `binary_pd_of_det_pos` on the identity form. -/
theorem binary_nonvacuous : ∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) → 0 < 1 * u ^ 2 + 2 * 0 * u * v + 1 * v ^ 2 :=
  binary_pd_of_det_pos 1 0 1 (by norm_num) 1 0 (by norm_num)

end GaiMua.Research.StandardConjectures.RSLTheory
