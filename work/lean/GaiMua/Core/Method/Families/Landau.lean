module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import GaiMua.Core.Method.Library

/-!
# The Landau family: a one-sided bound and nonnegative coefficients give convergence (M4.5-4)

The sign-only step of the RH/GRH formalization (Landau's theorem, `ChebyshevGrowthImpliesZeroFree` there) turns a
one-sided bound into a region where nothing can go wrong, because the coefficients are nonnegative. Its elementary
core, proved here: if `aₙ ≥ 0` and the partial sums `Σ_{n<N} aₙ rⁿ` are bounded above, then `Σ aₙ zⁿ` converges
absolutely for every complex `z` with `|z| ≤ r` — a bound at one real point controls the whole disc. (The singularity
statement of Landau and Vivanti–Pringsheim is the contrapositive reading; analytic continuation is not formalized
here.)

* `sound` (`[GM-MCL-001]`).
* `all_necessary` (`[GM-MCL-007]`): without nonnegativity, `aₙ = (-1)ⁿ`, `r = 1` (bounded partial sums; divergence at
  `z = -1`); without the one-sided bound, `aₙ = 1`, `r = 1`.
-/

@[expose] public section

namespace GaiMua.Method.Landau

open Finset

/-- An instance: the coefficients, the real point, the bound. -/
structure Inst where
  a : ℕ → ℝ
  r : ℝ
  B : ℝ

/-- Role 0: the coefficients are nonnegative. -/
def c0 (i : Inst) : Prop := ∀ n, 0 ≤ i.a n
/-- Role 1: the partial sums at the real point `r ≥ 0` are bounded. -/
def c1 (i : Inst) : Prop := 0 ≤ i.r ∧ ∀ N, ∑ n ∈ range N, i.a n * i.r ^ n ≤ i.B

/-- The Landau skeleton. -/
def skeleton : Skeleton Inst where
  decl := Library.landau
  certs i := [c0 i, c1 i]
  certs_length _ := rfl
  concl i := ∀ z : ℂ, ‖z‖ ≤ i.r → Summable fun n => ‖(i.a n : ℂ) * z ^ n‖
  sound i h := by
    obtain ⟨h0, hr, hB⟩ := certified2.1 h
    intro z hz
    have hs : Summable fun n => i.a n * i.r ^ n :=
      summable_of_sum_range_le (fun n => mul_nonneg (h0 n) (pow_nonneg hr n)) hB
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hs
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (h0 n)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (h0 n)

/-- **Soundness of the Landau method.** -/
@[gaimua_req "GM-MCL-001"]
theorem sound (i : Inst) (h : skeleton.Certified i) :
    ∀ z : ℂ, ‖z‖ ≤ i.r → Summable fun n => ‖(i.a n : ℂ) * z ^ n‖ :=
  skeleton.apply i h

theorem alt_partial : ∀ N, ∑ n ∈ range N, ((-1 : ℝ) ^ n) * 1 ^ n ≤ 1
  | 0 => by simp
  | N + 1 => by
    have key : ∀ N, ∑ n ∈ range N, ((-1 : ℝ) ^ n) * 1 ^ n = if N % 2 = 0 then 0 else 1 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ, ih]
        rcases Nat.mod_two_eq_zero_or_one N with h | h
        · have : (N + 1) % 2 = 1 := by omega
          simp [h, this, Even.neg_one_pow (Nat.even_iff.mpr h)]
        · have : (N + 1) % 2 = 0 := by omega
          simp [h, this, Odd.neg_one_pow (Nat.odd_iff.mpr h)]
    rw [key]
    split_ifs <;> norm_num

theorem not_summable_one : ¬ Summable fun _ : ℕ => (1 : ℝ) := by
  intro h
  have := h.tendsto_atTop_zero
  have h1 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique h1 this)

/-- **Every role of the Landau method is necessary.** -/
@[gaimua_req "GM-MCL-007"]
theorem all_necessary : AllNecessary skeleton := by
  intro r
  match r with
  | ⟨0, _⟩ =>
    refine ⟨⟨fun n => (-1) ^ n, 1, 1⟩, fun r' hr => ?_, fun h => ?_⟩
    · match r' with
      | ⟨0, _⟩ => exact absurd rfl hr
      | ⟨1, _⟩ => exact show c1 _ from ⟨zero_le_one, alt_partial⟩
    · have := h (-1) (by simp)
      refine not_summable_one (this.congr fun n => ?_)
      simp
  | ⟨1, _⟩ =>
    refine ⟨⟨fun _ => 1, 1, 0⟩, fun r' hr => ?_, fun h => ?_⟩
    · match r' with
      | ⟨0, _⟩ => exact show c0 _ from fun _ => zero_le_one
      | ⟨1, _⟩ => exact absurd rfl hr
    · have := h 1 (by simp)
      exact not_summable_one (this.congr fun n => by simp)

/-- **Nonempty instance (G-NONVACUOUS):** the series `1` (coefficient `1` at `n = 0`, `0` after) at `r = 1`. -/
theorem nonvacuous : skeleton.Certified ⟨fun n => if n = 0 then 1 else 0, 1, 1⟩ :=
  certified2.2 ⟨fun n => by dsimp only; split_ifs <;> norm_num, zero_le_one, fun N => by
    simp only [one_pow, mul_one, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs <;> norm_num⟩

end GaiMua.Method.Landau
