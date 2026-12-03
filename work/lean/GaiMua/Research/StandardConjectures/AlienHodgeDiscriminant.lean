import GaiMua.Research.StandardConjectures.AlienHodgeOverF

/-!
# Alien Hodge Motives: the discriminant field of a σ-block, and the one-bit reduction (plan v20.7, D91)

**The principle.** Let `B` be an even-rank Levelt block of a fixed-point world, with Betti form `B_B`. The determinant
of Frobenius on `B` is the quadratic character of the **discriminant field** `F_B = ℚ(√((−1)^{n/2} disc B_B))`. This is
the theorem of T. Saito (J. Algebraic Geom. 3 (1994)), applied blockwise to the motive cut out by `σ`.

At a prime `q` inert in `F_B`, `det = −1`, so the characteristic polynomial is anti-palindromic. It therefore
vanishes at both `1` and `−1` (`antipalindromic_one`, `antipalindromic_neg_one`). The block then acquires two Tate
lines, `L₊` (eigenvalue `+q²`) and `L₋` (eigenvalue `−q²`). Compare Elsenhans–Jahnel, arXiv:1106.3953, for the value
`P(−1)`.

This explains every wall seen so far, and predicts new ones:
* `H2`, `S33` (`C_B ≅ ⟨−1,−1⟩`, `F = ℚ(i)`): walls at `q ≡ 3 (mod 4)`;
* `S3` (`⟨−1,−3⟩`, `F = ℚ(√−3)`): walls at `q ≡ 2 (mod 3)`;
* rank-7 world 0 (`R_B = diag(1, 51, −2, −51)`, `disc ≡ 2`, `F = ℚ(√2)`): `det = (2/q)`, checked at 13 primes with
  exact Gauss-sum arithmetic (`tools/m5_hgmexact.py`);
* rank-7 world 1 (`disc ≡ 10`), world 2 (`disc ≡ 2`), world 3 (`disc ≡ 30`): the predicted characters match every prime
  computed.

**The one-bit reduction** (`lines_same_sign`, `rank4_wall_bit`). At an inert prime the two new lines have
discriminant `δ = d_B · (−Δ_U)`, where `U` is the non-Tate rest. Since `d_B > 0` and `−Δ_U > 0`, `δ > 0`, so the two
lines carry algebraic classes of the **same sign**. The Tate part of the block is therefore definite, and exactly one
sign is left undecided: the "one real sign". By `AlienHodgeOverF.anchor_principle`, a single anchor class of known
sign decides it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GaiMua.Research.StandardConjectures.AlienHodgeDiscriminant

open Finset

/-- **An anti-palindromic polynomial vanishes at `1`.** If `c (n − k) = −c k` for `k ≤ n`, then `∑_{k ≤ n} c k = 0`. -/
theorem antipalindromic_one (n : ℕ) (c : ℕ → ℚ) (h : ∀ k ≤ n, c (n - k) = -c k) :
    ∑ k ∈ range (n + 1), c k = 0 := by
  have hr : ∑ k ∈ range (n + 1), c k = ∑ k ∈ range (n + 1), c (n - k) := by
    rw [← sum_range_reflect]; simp
  have hneg : ∑ k ∈ range (n + 1), c (n - k) = -∑ k ∈ range (n + 1), c k := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun k hk => h k (Nat.lt_succ_iff.mp (mem_range.mp hk))
  linarith

/-- **An anti-palindromic polynomial of even degree vanishes at `−1`.** -/
theorem antipalindromic_neg_one (m : ℕ) (c : ℕ → ℚ) (h : ∀ k ≤ 2 * m, c (2 * m - k) = -c k) :
    ∑ k ∈ range (2 * m + 1), c k * (-1) ^ k = 0 := by
  set n := 2 * m
  have hpar : ∀ k ≤ n, ((-1 : ℚ) ^ (n - k)) = (-1) ^ k := by
    intro k hk
    have : (-1 : ℚ) ^ (n - k) * (-1) ^ k = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hk, show n = 2 * m from rfl, pow_mul]; norm_num
    have hk2 : ((-1 : ℚ) ^ k) * (-1) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℚ) ^ (n - k) = (-1) ^ (n - k) * ((-1) ^ k * (-1) ^ k) := by rw [hk2, mul_one]
      _ = ((-1) ^ (n - k) * (-1) ^ k) * (-1) ^ k := by ring
      _ = (-1) ^ k := by rw [this, one_mul]
  have hr : ∑ k ∈ range (n + 1), c k * (-1) ^ k = ∑ k ∈ range (n + 1), c (n - k) * (-1) ^ (n - k) := by
    rw [← sum_range_reflect]; simp
  have hneg : ∑ k ∈ range (n + 1), c (n - k) * (-1) ^ (n - k) = -∑ k ∈ range (n + 1), c k * (-1) ^ k := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [h k hk', hpar k hk']
    ring
  linarith

/-- **The two new lines have the same sign.** Let the values `xp`, `xm` of algebraic classes on `L₊`, `L₋` satisfy:
`xp xm δ` is a square modulo every large prime, with `δ > 0`. Then `xp` and `xm` have the same sign. -/
theorem lines_same_sign (xp xm δ : ℚ) (hp0 : xp ≠ 0) (hm0 : xm ≠ 0) (hδ : 0 < δ) (N : ℕ)
    (h : ∀ ℓ : ℕ, N < ℓ → ℓ.Prime → IsSquare ((SpinorTate.localInt (xp * xm * δ) : ZMod ℓ))) :
    0 < xp * xm :=
  SpinorTate.sign_by_square_class (xp * xm) δ (mul_ne_zero hp0 hm0) hδ N h

/-- **The one-bit reduction at a rank-4 wall.** Under the hypotheses of `lines_same_sign`, the Tate part
`L₊ ⊕ L₋` is positive definite if and only if the one sign `xp > 0`. -/
theorem rank4_wall_bit (xp xm δ : ℚ) (hp0 : xp ≠ 0) (hm0 : xm ≠ 0) (hδ : 0 < δ) (N : ℕ)
    (h : ∀ ℓ : ℕ, N < ℓ → ℓ.Prime → IsSquare ((SpinorTate.localInt (xp * xm * δ) : ZMod ℓ))) :
    (0 < xp ∧ 0 < xm) ↔ 0 < xp := by
  have hs := lines_same_sign xp xm δ hp0 hm0 hδ N h
  constructor
  · exact fun hh => hh.1
  · intro hp
    exact ⟨hp, by
      by_contra hn
      have : xm < 0 := lt_of_le_of_ne (not_lt.mp hn) hm0
      nlinarith⟩

/-- The anti-palindromic example `x² − 1` (`c = (−1, 0, 1)`), through `antipalindromic_neg_one`. -/
theorem antipalindromic_nonvacuous :
    ∑ k ∈ range (2 * 1 + 1), (fun k : ℕ => if k = 0 then (-1 : ℚ) else if k = 2 then 1 else 0) k * (-1) ^ k = 0 :=
  antipalindromic_neg_one 1 _ (fun k hk => by interval_cases k <;> norm_num)

end GaiMua.Research.StandardConjectures.AlienHodgeDiscriminant
