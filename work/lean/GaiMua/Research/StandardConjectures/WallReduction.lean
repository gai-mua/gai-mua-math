import GaiMua.Research.StandardConjectures.LiftForm

/-!
# The real place of a wall point (M5, plan v17.1 N4)

At a Dwork-type wall point, the invariant part V of the lift has the rational form λS of signature (3, 2)
(Hodge–Riemann for the Hodge numbers (1, 1, 1, 1, 1); the engine computes it for all six families). If the Tate part A
is spanned by cycles (C-TATE-HGM), its form is rational of rank 3 with positive discriminant (the lift-form channel),
and V ≅ A ⊥ W over ℚ for a rational binary form W (the transcendental complement). Diagonalize:
A = ⟨a₁, a₂, a₃⟩, W = ⟨w₁, w₂⟩.

* `even_negatives` — a ternary form with positive discriminant has zero or two negative entries.
* `bit_iff_complement_neg` — **the real-place conservation law**: when the five entries have exactly two negative
  signs, A is positive definite exactly when W is negative definite. The standard conjecture of Hodge type for A is
  thus equivalent to the definiteness of the transcendental complement.
-/

namespace GaiMua.Research.StandardConjectures.WallReduction

theorem even_negatives {a₁ a₂ a₃ : ℤ} (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (h₃ : a₃ ≠ 0) (hdisc : 0 < a₁ * a₂ * a₃) :
    (0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃) ∨ (a₁ < 0 ∧ a₂ < 0 ∧ 0 < a₃) ∨ (a₁ < 0 ∧ 0 < a₂ ∧ a₃ < 0) ∨
      (0 < a₁ ∧ a₂ < 0 ∧ a₃ < 0) := by
  rcases lt_or_gt_of_ne h₁ with n₁ | p₁ <;> rcases lt_or_gt_of_ne h₂ with n₂ | p₂ <;>
    rcases lt_or_gt_of_ne h₃ with n₃ | p₃
  · exfalso; nlinarith [mul_pos_of_neg_of_neg n₁ n₂]
  · exact Or.inr (Or.inl ⟨n₁, n₂, p₃⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨n₁, p₂, n₃⟩))
  · exfalso; nlinarith [mul_pos p₂ p₃]
  · exact Or.inr (Or.inr (Or.inr ⟨p₁, n₂, n₃⟩))
  · exfalso; nlinarith [mul_pos p₁ p₃]
  · exfalso; nlinarith [mul_pos p₁ p₂]
  · exact Or.inl ⟨p₁, p₂, p₃⟩

theorem bit_iff_complement_neg (a₁ a₂ a₃ w₁ w₂ : ℤ) (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (h₃ : a₃ ≠ 0)
    (hdisc : 0 < a₁ * a₂ * a₃)
    (hsig : (if a₁ < 0 then 1 else 0) + (if a₂ < 0 then 1 else 0) + (if a₃ < 0 then 1 else 0) +
      (if w₁ < 0 then 1 else 0) + (if w₂ < 0 then 1 else 0) = (2 : ℕ)) :
    (0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃) ↔ (w₁ < 0 ∧ w₂ < 0) := by
  rcases even_negatives h₁ h₂ h₃ hdisc with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ <;>
    split_ifs at hsig <;> simp only [Nat.reduceAdd] at hsig <;> omega

/-- **G-NONVACUOUS**: A = ⟨1, 1, 1⟩, W = ⟨−1, −1⟩. -/
theorem complement_nonvacuous : (0 < (1 : ℤ) ∧ 0 < (1 : ℤ) ∧ 0 < (1 : ℤ)) ↔ ((-1 : ℤ) < 0 ∧ (-1 : ℤ) < 0) :=
  bit_iff_complement_neg 1 1 1 (-1) (-1) one_ne_zero one_ne_zero one_ne_zero (by norm_num) (by norm_num)

end GaiMua.Research.StandardConjectures.WallReduction
