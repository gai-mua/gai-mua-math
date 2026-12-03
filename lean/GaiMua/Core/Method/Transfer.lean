module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.RCLike.Basic
public import GaiMua.Req

/-!
# Invariant transfer (E5): the bridges proved in M2.6

A bridge replaces the quantity a role measures by another one — zeros by prime sums, point counts by zeros, a sum
with cancellation by a sum of squares. The bridges here are the ones proved; the others enter as literature inputs
(E10) and are listed with these in `GaiMua.Core.Method.Catalogue`.

* `dft_inner`, `parseval` — Parseval for the discrete Fourier transform on `ℤ/Nℤ`:
  `Σₖ |𝓕Φ(k)|² = N Σⱼ |Φ(j)|²`. This is the bridge that **replaces the cancellation of a Gauss sum by an identity
  of squares**: the size of a transform is known exactly in `ℓ²`, whatever its phases.
* `parseval_dilate` — the same after the change of variable `k ↦ u k` by a unit `u`: the form in which K4-S iterates
  Parseval along the path quadric (`GaiMua.Campaigns.K4S`).
-/

@[expose] public section

open Finset ZMod ComplexConjugate

namespace GaiMua.Method.Transfer

variable {N : ℕ} [NeZero N]

theorem orthogonality (a : ZMod N) : ∑ k : ZMod N, stdAddChar (k * a) = if a = 0 then (N : ℂ) else 0 := by
  rw [AddChar.sum_mulShift a (isPrimitive_stdAddChar N), ZMod.card]
  split_ifs <;> simp

/-- **Parseval, inner-product form.** -/
@[gaimua_req "GM-MCL-014"]
theorem dft_inner (Φ Ψ : ZMod N → ℂ) : ∑ k, 𝓕 Φ k * conj (𝓕 Ψ k) = N * ∑ j, Φ j * conj (Ψ j) := by
  calc ∑ k, 𝓕 Φ k * conj (𝓕 Ψ k)
      = ∑ k, ∑ j, ∑ j', stdAddChar (k * (j' - j)) * (Φ j * conj (Ψ j')) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dft_apply, dft_apply, map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
        simp only [smul_eq_mul, map_mul]
        rw [← AddChar.map_neg_eq_conj, neg_neg]
        have : stdAddChar (k * (j' - j)) = stdAddChar (-(j * k)) * stdAddChar (j' * k) := by
          rw [← AddChar.map_add_eq_mul]
          congr 1
          ring
        rw [this]
        ring
    _ = ∑ j, ∑ j', (∑ k, stdAddChar (k * (j' - j))) * (Φ j * conj (Ψ j')) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ = N * ∑ j, Φ j * conj (Ψ j) := by
        simp only [orthogonality, sub_eq_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Finset.mul_sum]

/-- **Parseval.** `Σₖ |𝓕Φ(k)|² = N Σⱼ |Φ(j)|²`. -/
@[gaimua_req "GM-MCL-014"]
theorem parseval (Φ : ZMod N → ℂ) : ∑ k, ‖𝓕 Φ k‖ ^ 2 = N * ∑ j, ‖Φ j‖ ^ 2 := by
  have h := dft_inner Φ Φ
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

/-- **Parseval after a change of variable by a unit.** -/
@[gaimua_req "GM-MCL-014"]
theorem parseval_dilate (Φ : ZMod N → ℂ) (u : (ZMod N)ˣ) :
    ∑ y, ‖𝓕 Φ (u * y)‖ ^ 2 = N * ∑ j, ‖Φ j‖ ^ 2 := by
  rw [← parseval Φ]
  exact Fintype.sum_bijective (fun y => (u : ZMod N) * y) (Units.mulLeft_bijective u) _ _ fun _ => rfl

end GaiMua.Method.Transfer
