import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Hodge type in codimension 2 on divisor products, in every dimension `2m` (M5, the engine's conjecture C-HR-q^m)

The engine's sweep (`gaimua.discover.hodge_mine`) on worlds created from data proposed: *for `F = q^m` with `q` of
signature `(1, r − 1)`, the Hodge-type form is positive definite on primitive products of divisors*. Its certificate
generator (`tools/m5_certgen.py`) then found, by exact interpolation and exact re-checks for `m = 2, …, 6`
(dimensions 4 to 12), the closed forms (orthogonal basis, `L = e₀`, `d = q(eᵢ)`, `y = (2m − 5)!!`, `j = 2m − 4`):

* `Q = y d₀^{m−2} (2 Σ dₐd_b S_ab² + t²) + 4(m−2) y d₀^{m−1} S₀₀ t + 8(m−2) y d₀^{m−1} Σ_c d_c S₀c² + E d₀^m S₀₀²`,
  `t = Σ dₐ Sₐₐ`, `E = j(j − 2)(j − 1)!!` (the four classes all matched with zeros);
* `∫ a L^{2m−3} e_c = 2 (2m − 3)!! d₀^{m−1} d_c S₀c` for `c ≠ 0`, and `(2m − 3)!! d₀^{m−1} (t + (2m − 2) d₀ S₀₀)` for `c = 0`.

On primitive classes these give **`Q = y d₀^{m−2} (2 Σ_{a,b≠0} dₐd_b S_ab² + (4m − 2) d₀² S₀₀²)`**, which is positive. This
module proves that step for every `m` (`qm_positive`): the closed forms enter as hypotheses (`hQ`, `hprim0`, `hprimc`),
the identities the generator checked; for `m = 2` they are the theorems `Fujiki.Q_closed` and `Fujiki.prim_value`. The
counting proof of the closed forms for general `m` (perfect matchings of `a, b, c, e` and `2m − 4` copies of `L`) is
not formalized here.
-/

namespace GaiMua.Research.StandardConjectures.FujikiAll

open Finset

variable {k : ℕ}

/-- **The engine's closed form is positive on primitive classes, in every dimension `2m`.** -/
theorem qm_positive (m : ℕ) (hm : 2 ≤ m) (d : Fin (k + 1) → ℝ) (hd0 : 0 < d 0) (hdi : ∀ i, i ≠ 0 → d i < 0)
    (S : Fin (k + 1) → Fin (k + 1) → ℝ) (hS : ∀ a b, S a b = S b a) (y E Q : ℝ) (hy : 0 < y)
    (hE : E = ((2 * m - 4 : ℕ) : ℝ) * ((2 * m - 6 : ℤ) : ℝ) * y)
    (hQ : Q = y * d 0 ^ (m - 2) * (2 * ∑ a, ∑ b, d a * d b * S a b ^ 2 + (∑ a, d a * S a a) ^ 2)
      + 4 * (m - 2) * y * d 0 ^ (m - 1) * S 0 0 * (∑ a, d a * S a a)
      + 8 * (m - 2) * y * d 0 ^ (m - 1) * ∑ c, d c * S 0 c ^ 2 + E * d 0 ^ m * S 0 0 ^ 2)
    (hprimc : ∀ c, c ≠ 0 → S 0 c = 0) (hprim0 : ∑ a, d a * S a a + (2 * m - 2) * d 0 * S 0 0 = 0)
    (h0 : ∃ a b, S a b ≠ 0) : 0 < Q := by
  have htr : ∑ a, d a * S a a = -((2 * m - 2) * d 0 * S 0 0) := by linarith
  have hoff : ∑ c, d c * S 0 c ^ 2 = d 0 * S 0 0 ^ 2 := by
    rw [Finset.sum_eq_single 0 (fun c _ hc => by rw [hprimc c hc]; ring) (by simp)]
  -- the off-diagonal-free double sum
  set g : Fin (k + 1) → Fin (k + 1) → ℝ := fun a b => if a = 0 ∨ b = 0 then 0 else d a * d b * S a b ^ 2 with hg
  have hgnn : ∀ a b, 0 ≤ g a b := by
    intro a b
    simp only [hg]
    split_ifs with h
    · exact le_refl 0
    · push Not at h
      have := mul_pos_of_neg_of_neg (hdi a h.1) (hdi b h.2); positivity
  have hterm : ∀ a b, d a * d b * S a b ^ 2 = (if a = 0 ∧ b = 0 then d 0 * d 0 * S 0 0 ^ 2 else 0) + g a b := by
    intro a b
    simp only [hg]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb; simp
    · subst ha
      have h1 : S 0 b = 0 := hprimc b hb
      rw [if_neg (fun h => hb h.2), if_pos (Or.inl rfl), h1]; ring
    · subst hb
      have h1 : S a 0 = 0 := (hS a 0).trans (hprimc a ha)
      rw [if_neg (fun h => ha h.1), if_pos (Or.inr rfl), h1]; ring
    · rw [if_neg (fun h => ha h.1), if_neg (fun h => h.elim ha hb)]; ring
  have hsplit : ∑ a, ∑ b, d a * d b * S a b ^ 2 = d 0 * d 0 * S 0 0 ^ 2 + ∑ a, ∑ b, g a b := by
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b]
    simp only [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single 0 (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha]) (by simp)]
    rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have hrest : 0 ≤ ∑ a, ∑ b, g a b := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hgnn a b
  have hm2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub hm]; norm_num
  have hp1 : d 0 ^ (m - 1) = d 0 ^ (m - 2) * d 0 := by
    rw [← pow_succ]; congr 1; omega
  have hp0 : d 0 ^ m = d 0 ^ (m - 2) * d 0 ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hEval : E = ((2 * (m : ℝ) - 4) * (2 * (m : ℝ) - 6)) * y := by
    rw [hE]
    have h1 : ((2 * m - 4 : ℕ) : ℝ) = 2 * (m : ℝ) - 4 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h2 : ((2 * m - 6 : ℤ) : ℝ) = 2 * (m : ℝ) - 6 := by push_cast; ring
    rw [h1, h2]
  -- the form on primitive classes
  have hform : Q = y * d 0 ^ (m - 2) * (2 * ∑ a, ∑ b, g a b + (4 * (m : ℝ) - 2) * (d 0 * S 0 0) ^ 2) := by
    rw [hQ, htr, hoff, hsplit, hp1, hp0, hEval]
    ring
  rw [hform]
  have hd0m : 0 < d 0 ^ (m - 2) := pow_pos hd0 _
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨a, b, hab⟩ := h0
  by_cases hz : a = 0 ∨ b = 0
  · have h00 : S 0 0 ≠ 0 := by
      rcases hz with rfl | rfl
      · by_cases hb : b = 0
        · subst hb; exact hab
        · exact absurd (hprimc b hb) hab
      · by_cases ha : a = 0
        · subst ha; exact hab
        · exact absurd ((hS a 0).trans (hprimc a ha)) hab
    have : 0 < (4 * (m : ℝ) - 2) * (d 0 * S 0 0) ^ 2 := by
      have : 0 < (d 0 * S 0 0) ^ 2 := by positivity
      nlinarith
    have := mul_pos hy hd0m
    nlinarith
  · push Not at hz
    have hpos : 0 < g a b := by
      simp only [hg]
      rw [if_neg (fun h => h.elim hz.1 hz.2)]
      have := mul_pos_of_neg_of_neg (hdi a hz.1) (hdi b hz.2); positivity
    have hge : g a b ≤ ∑ a, ∑ b, g a b :=
      le_trans (Finset.single_le_sum (fun b _ => hgnn a b) (Finset.mem_univ b))
        (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hgnn a b) (Finset.mem_univ a))
    have h4 : 0 ≤ (4 * (m : ℝ) - 2) * (d 0 * S 0 0) ^ 2 := by
      have : 0 ≤ (d 0 * S 0 0) ^ 2 := sq_nonneg _
      nlinarith
    have := mul_pos hy hd0m
    nlinarith

end GaiMua.Research.StandardConjectures.FujikiAll
