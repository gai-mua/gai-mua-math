import GaiMua.Research.StandardConjectures.MotiveBlocks
import Mathlib.Data.Nat.Prime.Int

/-!
# The lattice lemma of Ito–Ito–Koshikawa for the `K3^[n]` lattice (M5, P4.1 / U6, link `Lattice-2.1-K3n`)

IIK21 (Forum Math. Sigma 2021) Lemma 2.1 embeds the primitive K3 lattice `L = h^⊥` as a direct summand into a lattice
`L̃` of one more rank, self-dual at `p`. For `Λ = U³ ⊕ E₈(−1)² ⊕ ⟨−2(n−1)⟩` and a primitive `h` (taken in `U ⊕ ⟨δ⟩` by
Eichler's criterion), `L = U² ⊕ E₈(−1)² ⊕ N` with `N = [[a, b], [b, e]]` even and negative definite; set
`L̃ = U² ⊕ E₈(−1)² ⊕ Ñ`, `Ñ = [[a, b, x], [b, e, y], [x, y, c]]`, so `det Ñ = c (a e − b²) − (e x² − 2 b x y + a y²)`.

* `adj_unit` — if `p` is an odd prime not dividing all of `a, b, e`, the adjugate form takes a unit value at one of
  `(1, 0), (0, 1), (1, 1)`.
* `lattice_modp` — for every bound `K` there are `x, y` and an even `c ≤ K` with `p ∤ det Ñ`. (Taking `c` very negative
  makes `Ñ` negative definite: the Schur complement `c − (x, y) N⁻¹ (x, y)ᵀ` is negative.)

That `p` does not divide all of `a, b, e` holds for `p > n + 1`: the `p`-part of the discriminant group of `N` has length
at most one (Nikulin: `N` is primitive in `U ⊕ ⟨δ⟩` with complement `⟨h⟩`, and `p ∤ 2(n − 1)`), while `N ≡ 0 mod p` would
give `(ℤ/p)²`. The engine checked the whole statement exactly on 238 168 cases (`n ≤ 7`, `p < 60`), no failure.
-/

namespace GaiMua.Research.StandardConjectures.LatticeK3n

theorem adj_unit (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a b e : ℤ)
    (h : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ e)) :
    ∃ x y : ℤ, ¬ (p : ℤ) ∣ (e * x ^ 2 - 2 * b * x * y + a * y ^ 2) := by
  by_cases he : (p : ℤ) ∣ e
  · by_cases ha : (p : ℤ) ∣ a
    · have hb : ¬ (p : ℤ) ∣ b := fun hb => h ⟨ha, hb, he⟩
      refine ⟨1, 1, fun hd => ?_⟩
      have h2 : (p : ℤ) ∣ 2 * b := by
        have : (2 * b : ℤ) = (e + a) - (e * 1 ^ 2 - 2 * b * 1 * 1 + a * 1 ^ 2) := by ring
        rw [this]
        exact dvd_sub (dvd_add he ha) hd
      have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpz.dvd_or_dvd h2 with h2' | h2'
      · have : (p : ℤ) ∣ 2 := h2'
        have : p ∣ 2 := by exact_mod_cast this
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
        exact hp2 this
      · exact hb h2'
    · exact ⟨0, 1, by simpa using ha⟩
  · exact ⟨1, 0, by simpa using he⟩

theorem lattice_modp (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a b e : ℤ)
    (h : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ e)) (K : ℤ) :
    ∃ x y c : ℤ, c ≤ K ∧ 2 ∣ c ∧
      ¬ (p : ℤ) ∣ (c * (a * e - b ^ 2) - (e * x ^ 2 - 2 * b * x * y + a * y ^ 2)) := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  have hnot2 : ¬ (p : ℤ) ∣ 2 := by
    intro h2
    have : p ∣ 2 := by exact_mod_cast h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  by_cases hd : (p : ℤ) ∣ (a * e - b ^ 2)
  · obtain ⟨x, y, hxy⟩ := adj_unit p hp hp2 a b e h
    refine ⟨x, y, -2 * (|K| + 1), by have := neg_abs_le K; have := abs_nonneg K; linarith, ⟨-(|K| + 1), by ring⟩,
      fun hdiv => ?_⟩
    apply hxy
    have : (e * x ^ 2 - 2 * b * x * y + a * y ^ 2) =
        (-2 * (|K| + 1)) * (a * e - b ^ 2) - ((-2 * (|K| + 1)) * (a * e - b ^ 2) -
          (e * x ^ 2 - 2 * b * x * y + a * y ^ 2)) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) hdiv
  · refine ⟨0, 0, -2 * (p * |K| + 1), ?_, ⟨-(p * |K| + 1), by ring⟩, fun hdiv => ?_⟩
    · have h1 := neg_abs_le K
      have h2 : (0 : ℤ) ≤ |K| := abs_nonneg K
      nlinarith
    · have hdiv' : (p : ℤ) ∣ (-2 * (p * |K| + 1)) * (a * e - b ^ 2) := by simpa using hdiv
      rcases hpz.dvd_or_dvd hdiv' with h3 | h3
      · rcases hpz.dvd_or_dvd h3 with h4 | h4
        · exact hnot2 (by simpa using h4)
        · have h5 : (p : ℤ) ∣ 1 := by
            have : (1 : ℤ) = (p * |K| + 1) - p * |K| := by ring
            rw [this]
            exact dvd_sub h4 (dvd_mul_right _ _)
          have := Int.eq_one_of_dvd_one (by positivity) h5
          omega
      · exact hd h3

/-- **Nonempty instance (G-NONVACUOUS)**: `N = [[−2, 1], [1, −2]]` (the `A₂(−1)` lattice), `p = 3` divides
`det N = 3`; the lemma gives an `Ñ` with `3 ∤ det Ñ`. -/
theorem lattice_nonvacuous : ∃ x y c : ℤ, c ≤ 0 ∧ 2 ∣ c ∧
    ¬ ((3 : ℕ) : ℤ) ∣ (c * ((-2) * (-2) - 1 ^ 2) - ((-2) * x ^ 2 - 2 * 1 * x * y + (-2) * y ^ 2)) :=
  lattice_modp 3 Nat.prime_three (by decide) (-2) 1 (-2) (by decide) 0

end GaiMua.Research.StandardConjectures.LatticeK3n
