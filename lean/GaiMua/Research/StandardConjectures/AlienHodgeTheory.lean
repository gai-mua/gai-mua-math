import GaiMua.Research.StandardConjectures.AlienHodgeWorlds

/-!
# Alien Hodge Motives — principles as theorems (plan v20.5, D89)

Two principles of the AHM theory, stated and proved on the fixed-point worlds.

* **The alien sign flip** (`alien_sign_flip`). In the world `H2` the Betti form on the CM block `C_B` is negative
  definite: every nonzero vector of `C_B = diag(−4, −64)` has negative square. Yet at every inert prime, every algebraic
  class of `C` has positive square. The sign of an algebraic class is not the Betti (archimedean Hodge) sign of the block
  it lives in. It is the **alien Hodge sign**: `C` has Newton slopes `(2, 2)` at an inert prime, so its alien Hodge type
  is `(2, 2)`, of positive sign. This is the Alien Hodge conjecture (C-AHC) proved in a case.
* **Complete prime coverage** (`summand_hr_split`, `summand_hr_inert`). On the hypergeometric summand the Tate part is:
  - the line `L` at primes split in the CM field of `C`;
  - `L ⊕ C` at inert primes, as long as the transcendental block `W` is not Tate.
  In both cases the intersection form on algebraic classes is positive definite. The exceptional primes, where `W` is
  Tate, are listed by the engine: for `H2`, only `q = 31` among the solved primes below `170`
  (`out/m5/v20/h2-exceptional.json`). For `H2` there the engine also matched the Frobenius factor of `C` with that of
  `η(4τ)⁶ ∈ S₃(16, χ₋₄)` at 45 primes, and found the line sign to be `(−2/q)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GaiMua.Research.StandardConjectures.AlienHodgeTheory

open GaiMua.Base.Hilbert GaiMua.Research.StandardConjectures.AlienHodgeNode1
  GaiMua.Research.StandardConjectures.AlienHodgeWorlds

/-- The Betti form of `C_B` (times 256) in the eigenbasis. -/
def bettiC (v : Fin 2 → ℤ) : ℤ := -4 * v 0 ^ 2 - 64 * v 1 ^ 2

/-- `bettiC` is the form of `Eminusᵀ S Eminus`. -/
theorem bettiC_eq (v : Fin 2 → ℤ) :
    bettiC v = (dotProduct v ((Eminus.transpose * AlienHodgeNode1.S * Eminus).mulVec v)) := by
  rw [gram_minus]
  simp [bettiC, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The Betti form of `C_B` is negative definite. -/
theorem bettiC_neg (v : Fin 2 → ℤ) (hv : v ≠ 0) : bettiC v < 0 := by
  have : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext fun i => by fin_cases i <;> simp [h.1, h.2])
  unfold bettiC
  rcases this with h | h
  · have : 0 < v 0 ^ 2 := by positivity
    nlinarith [sq_nonneg (v 1)]
  · have : 0 < v 1 ^ 2 := by positivity
    nlinarith [sq_nonneg (v 0)]

/-- **The alien sign flip.** The Betti form of `C` is negative definite, and at an inert prime `q` every algebraic
class `r` of `C` satisfying the local hypotheses of `cm_block_pos` (`c > 0`, `q ∤ c`) is positive. -/
theorem alien_sign_flip {c : ℤ} (hc : 0 < c) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqc : ¬ (q : ℤ) ∣ c) :
    (∀ v : Fin 2 → ℤ, v ≠ 0 → bettiC v < 0) ∧
      ∀ r : ℤ, r ≠ 0 → ∀ S : Finset ℕ, q ∈ S → Good S r (-1) → Good S (-c) (-1) →
        (∀ ℓ ∈ S, ℓ ≠ q → GaiMua.Attack.hilbert r (-1) ℓ = GaiMua.Attack.hilbert (-c) (-1) ℓ) →
        GaiMua.Attack.hilbert r (-1) q = -1 → 0 < r :=
  ⟨bettiC_neg, fun r hr S hqS g1 g2 hl hrq => cm_block_pos hr hc hq hq2 hqS g1 g2 hqc hl hrq⟩

/-- **Split primes**: the Tate part is the line; its algebraic classes are positive and the form on them is positive
definite. -/
theorem summand_hr_split (Zp : List ℚ)
    (hp : ∀ x ∈ Zp, x ≠ 0 ∧ ∃ u : ℚ, 0 < u ∧ ∃ N : ℕ, ∀ ℓ : ℕ, N < ℓ → ℓ.Prime →
      IsSquare ((SpinorTate.localInt (x * u) : ZMod ℓ))) :
    (∀ x ∈ Zp, 0 < x) ∧ ∀ (n : ℕ) (d : Fin n → ℚ), (∀ i, d i ∈ Zp) →
      ∀ y : Fin n → ℚ, y ≠ 0 → 0 < ∑ i, d i * y i ^ 2 := by
  have h1 : ∀ x ∈ Zp, 0 < x := fun x hx => by
    obtain ⟨h0, u, hu, N, hN⟩ := hp x hx
    exact line_pos x u h0 hu N hN
  exact ⟨h1, fun n d hd => diag_pos_def d fun i => h1 _ (hd i)⟩

/-- **Inert primes**: the Tate part is `L ⊕ C`; this is `node1_hr`. -/
theorem summand_hr_inert {c : ℤ} (hc : 0 < c) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqc : ¬ (q : ℤ) ∣ c)
    (Zp : List ℚ) (Zm : List ℤ)
    (hp : ∀ x ∈ Zp, x ≠ 0 ∧ ∃ u : ℚ, 0 < u ∧ ∃ N : ℕ, ∀ ℓ : ℕ, N < ℓ → ℓ.Prime →
      IsSquare ((SpinorTate.localInt (x * u) : ZMod ℓ)))
    (hm : ∀ r ∈ Zm, r ≠ 0 ∧ ∃ S : Finset ℕ, q ∈ S ∧ Good S r (-1) ∧ Good S (-c) (-1) ∧
      (∀ ℓ ∈ S, ℓ ≠ q → GaiMua.Attack.hilbert r (-1) ℓ = GaiMua.Attack.hilbert (-c) (-1) ℓ) ∧
      GaiMua.Attack.hilbert r (-1) q = -1) :
    ∀ (n : ℕ) (d : Fin n → ℚ), (∀ i, d i ∈ Zp ∨ ∃ r ∈ Zm, d i = r) →
      ∀ y : Fin n → ℚ, y ≠ 0 → 0 < ∑ i, d i * y i ^ 2 :=
  (node1_hr hc hq hq2 hqc Zp Zm hp hm).2.2

end GaiMua.Research.StandardConjectures.AlienHodgeTheory
