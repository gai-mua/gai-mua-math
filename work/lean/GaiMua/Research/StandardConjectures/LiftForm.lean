import GaiMua.Research.StandardConjectures.RSLTheory

/-!
# The lift-form channel (M5, plan v16.1 Y5/Y8)

At a wall point of the Dwork sextic family, V = A ⊕ W (Tate part, non-Tate part) at every ℓ ≠ p, and V carries the
rational form λS of the lift (Beukers–Heckman). On W the restriction is μ_ℓ·N for a fixed rational F-invariant form N
and an unknown μ_ℓ ∈ ℚ_ℓ^×. Then ε_ℓ(A) = κ_ℓ · η_ℓ with κ_ℓ computable and η_ℓ = (μ_ℓ, −det N)_ℓ, the norm class of
the local hermitian form on W.

* `hilbert_split` — at an odd ℓ where −det N is a unit square (ℓ splits in E_W), η_ℓ = 1 for every μ_ℓ: the leaf
  ε_ℓ(A) is decided by the lift-form data alone.
* `hilbert_ramified` — at an odd ℓ dividing −det N exactly once (ℓ ramified in E_W), the units 1 and a non-residue give
  opposite η_ℓ: no choice of μ_ℓ is forced by the rational data, which is the invisibility at the ramified primes.
-/

namespace GaiMua.Research.StandardConjectures.LiftForm

open GaiMua.Base.Hilbert

/-- **Split primes decide the leaf.** If `x` is a unit at the odd prime `p` and a square mod `p`, then `(μ, x)_p = 1`
for every nonzero `μ`. -/
theorem hilbert_split (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (μ x : ℤ) (hμ : μ ≠ 0) (hx : ¬ (p : ℤ) ∣ x)
    (hsq : IsSquare ((x : ℤ) : ZMod p)) : GaiMua.Attack.hilbert μ x p = 1 := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ dvd_zero _)
  rw [hilbert_odd p hp2 μ x hμ hx0]
  unfold hOdd
  rw [splitP_unit p hp.out hx]
  simp only [mul_zero, zero_mul, pow_zero, one_mul, mul_one]
  have hz : ((x : ℤ) : ZMod p) ≠ 0 := fun h => hx ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h)
  rw [(legendreSym.eq_one_iff p hz).mpr hsq, one_pow]

/-- **Ramified primes do not decide the leaf.** If `x = p·u` with `u` a unit at the odd prime `p`, then the unit `1`
and any non-residue `n` give opposite symbols `(1, x)_p = 1` and `(n, x)_p = −1`. -/
theorem hilbert_ramified (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (u n : ℤ) (hu : ¬ (p : ℤ) ∣ u)
    (hn : ¬ (p : ℤ) ∣ n) (hns : ¬ IsSquare ((n : ℤ) : ZMod p)) :
    GaiMua.Attack.hilbert 1 (p * u) p = 1 ∧ GaiMua.Attack.hilbert n (p * u) p = -1 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero _)
  have hn0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero _)
  have s1 : GaiMua.Attack.splitP p ((p : ℤ) * u) = (1, u) := by
    have := splitP_of p hp.out (α := 1) hu
    simpa using this
  constructor
  · rw [hilbert_odd p hp2 _ _ one_ne_zero (mul_ne_zero hp0 hu0)]
    unfold hOdd
    rw [splitP_unit p hp.out (not_dvd_one p hp.out), s1]
    simp
  · rw [hilbert_odd p hp2 _ _ hn0 (mul_ne_zero hp0 hu0)]
    unfold hOdd
    rw [splitP_unit p hp.out hn, s1]
    simp only [zero_mul, pow_zero, one_mul, pow_one, mul_one, pow_zero]
    exact (legendreSym.eq_neg_one_iff p).mpr hns

/-- **G-NONVACUOUS** for both: at `p = 19`, `x = 5` is a square (`9² = 81 ≡ 5`), and `2` is a non-residue. -/
theorem split_nonvacuous : GaiMua.Attack.hilbert 7 5 19 = 1 ∧ GaiMua.Attack.hilbert 2 (19 * 3) 19 = -1 := by
  decide

end GaiMua.Research.StandardConjectures.LiftForm
