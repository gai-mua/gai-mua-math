module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import GaiMua.Req

/-!
# Campaign K9, Problem 20: nerve baselines between GRPO and RLOO

The rewards `r₁, …, r_G` of one group have a covariance `S`; the advantage of rollout `i` under baseline weights `w`
(zero at `i`, summing to one — the degree-normalised weights of a weighted nerve at `i`) is `rᵢ − Σⱼ wⱼ rⱼ`, a
linear combination with coefficients `c = eᵢ − w`, whose variance is the quadratic form `cᵀ S c` (`quadVar`). All
baselines in the family are conditionally unbiased when the rewards share a mean, since the weights sum to one
([S02, §6.2.5, p. 1363]); the question of Problem 20 is their variance at matched sampling cost (the same `G`
rollouts, the same rewards, only the weights differ).

* `grpo_eq_scaled_rloo`: the GRPO advantage `rᵢ − mean` is `(G−1)/G` times the RLOO advantage
  `rᵢ − mean of the others` — identical up to the learning-rate rescaling (`[GM-TOP-211]`).
* `rloo_optimal_uncorrelated`: for uncorrelated rewards of equal variance, the variance of a nerve baseline is
  `σ² (1 + 1/(G−1) + Σⱼ (wⱼ − 1/(G−1))²)`; the uniform leave-one-out weights (RLOO) are optimal, and every other
  member of the family is strictly worse (`rloo_strictly_optimal`). Under this hypothesis no nerve beats RLOO, and
  GRPO matches it after rescaling.
* `chart_nerve_beats_rloo`: four rollouts, the first two sharing a chart with correlation `ρ`, the other two
  independent, unit variances (the configuration of §36.13). The weighted nerve at the first rollout with weights
  `(ρ + (1−ρ)/3, (1−ρ)/3, (1−ρ)/3)` has variance exactly `2ρ²/3` below RLOO: strictly smaller for every `ρ ≠ 0`,
  hence strictly smaller than RLOO and than GRPO at matched scale. At `ρ = 4/5` the weights are
  `(13/15, 1/15, 1/15)` and the variances `28/75` against `4/5` (`chart_nerve_fixture`).

The statements are about the variance of the advantage. They bound the variance of the policy-gradient estimate
only under the further hypothesis that the baseline is independent of the rollout's score, which holds for the
uncorrelated case and is not claimed for the correlated one.
-/

@[expose] public section

open Finset BigOperators

namespace GaiMua.NerveBaselines

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The variance of `Σⱼ cⱼ rⱼ` for rewards with covariance `S`. -/
def quadVar (S : ι → ι → ℚ) (c : ι → ℚ) : ℚ := ∑ j, ∑ k, c j * c k * S j k

/-- The coefficients of the advantage of rollout `i` under baseline weights `w`. -/
def advCoeff (i : ι) (w : ι → ℚ) (j : ι) : ℚ := if j = i then 1 else -w j

/-- The uniform leave-one-out weights (RLOO). -/
def uniformLoo (i : ι) (j : ι) : ℚ := if j = i then 0 else 1 / ((Fintype.card ι : ℚ) - 1)

theorem quadVar_diag (s : ℚ) (c : ι → ℚ) :
    quadVar (fun j k => if j = k then s else 0) c = s * ∑ j, c j ^ 2 := by
  unfold quadVar
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [mul_ite]
  ring

theorem sum_advCoeff_sq (i : ι) (w : ι → ℚ) :
    ∑ j, advCoeff i w j ^ 2 = 1 + ∑ j ∈ univ.erase i, w j ^ 2 := by
  rw [← add_sum_erase univ (fun j => advCoeff i w j ^ 2) (mem_univ i)]
  have h1 : advCoeff i w i ^ 2 = 1 := by simp [advCoeff]
  have h2 : ∑ j ∈ univ.erase i, advCoeff i w j ^ 2 = ∑ j ∈ univ.erase i, w j ^ 2 :=
    sum_congr rfl fun j hj => by simp [advCoeff, ne_of_mem_erase hj]
  simp only [h1, h2]

/-- The sum of squares of weights summing to one over the `G − 1` others, centred at the uniform weight. -/
theorem sq_decomp (i : ι) (w : ι → ℚ) (hn : 2 ≤ Fintype.card ι) (hw : ∑ j ∈ univ.erase i, w j = 1) :
    ∑ j ∈ univ.erase i, w j ^ 2 =
      1 / ((Fintype.card ι : ℚ) - 1) + ∑ j ∈ univ.erase i, (w j - 1 / ((Fintype.card ι : ℚ) - 1)) ^ 2 := by
  have hc : ((univ.erase i).card : ℚ) = (Fintype.card ι : ℚ) - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ]
    push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card ι)]
    ring
  have hpos : (Fintype.card ι : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ Fintype.card ι := by exact_mod_cast hn
    linarith
  have expand : ∑ j ∈ univ.erase i, (w j - 1 / ((Fintype.card ι : ℚ) - 1)) ^ 2 =
      ∑ j ∈ univ.erase i, w j ^ 2 - 2 * (1 / ((Fintype.card ι : ℚ) - 1)) * ∑ j ∈ univ.erase i, w j +
        ((univ.erase i).card : ℚ) * (1 / ((Fintype.card ι : ℚ) - 1)) ^ 2 := by
    set u := 1 / ((Fintype.card ι : ℚ) - 1)
    have e : ∀ x ∈ univ.erase i, (w x - u) ^ 2 = w x ^ 2 - 2 * u * w x + u ^ 2 := fun x _ => by ring
    rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [expand, hw, hc]
  field_simp
  ring

/-- **RLOO is optimal for uncorrelated rewards of equal variance.** For every member of the nerve family. -/
@[gaimua_req "GM-TOP-162"]
theorem rloo_optimal_uncorrelated (i : ι) (w : ι → ℚ) (s : ℚ) (hs : 0 ≤ s) (hn : 2 ≤ Fintype.card ι)
    (hw : ∑ j ∈ univ.erase i, w j = 1) :
    quadVar (fun j k => if j = k then s else 0) (advCoeff i (uniformLoo i)) ≤
      quadVar (fun j k => if j = k then s else 0) (advCoeff i w) := by
  have hu : ∑ j ∈ univ.erase i, uniformLoo i j = 1 := by
    have : ∀ j ∈ univ.erase i, uniformLoo i j = 1 / ((Fintype.card ι : ℚ) - 1) := fun j hj => by
      simp [uniformLoo, ne_of_mem_erase hj]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ]
    have h2 : (2 : ℚ) ≤ Fintype.card ι := by exact_mod_cast hn
    have h3 : (Fintype.card ι : ℚ) - 1 ≠ 0 := by linarith
    push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card ι)]
    field_simp
  rw [quadVar_diag, quadVar_diag, sum_advCoeff_sq, sum_advCoeff_sq, sq_decomp i w hn hw,
    sq_decomp i (uniformLoo i) hn hu]
  have h0 : ∑ j ∈ univ.erase i, (uniformLoo i j - 1 / ((Fintype.card ι : ℚ) - 1)) ^ 2 = 0 := by
    refine sum_eq_zero fun j hj => ?_
    simp [uniformLoo, ne_of_mem_erase hj]
  rw [h0]
  have : 0 ≤ ∑ j ∈ univ.erase i, (w j - 1 / ((Fintype.card ι : ℚ) - 1)) ^ 2 :=
    sum_nonneg fun j _ => sq_nonneg _
  nlinarith

/-- Every other member of the family is strictly worse, when the variance is positive. -/
@[gaimua_req "GM-TOP-162"]
theorem rloo_strictly_optimal (i : ι) (w : ι → ℚ) (s : ℚ) (hs : 0 < s) (hn : 2 ≤ Fintype.card ι)
    (hw : ∑ j ∈ univ.erase i, w j = 1) (j₀ : ι) (hj₀ : j₀ ≠ i)
    (hne : w j₀ ≠ 1 / ((Fintype.card ι : ℚ) - 1)) :
    quadVar (fun j k => if j = k then s else 0) (advCoeff i (uniformLoo i)) <
      quadVar (fun j k => if j = k then s else 0) (advCoeff i w) := by
  have hu : ∑ j ∈ univ.erase i, uniformLoo i j = 1 := by
    have : ∀ j ∈ univ.erase i, uniformLoo i j = 1 / ((Fintype.card ι : ℚ) - 1) := fun j hj => by
      simp [uniformLoo, ne_of_mem_erase hj]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ]
    have h2 : (2 : ℚ) ≤ Fintype.card ι := by exact_mod_cast hn
    have h3 : (Fintype.card ι : ℚ) - 1 ≠ 0 := by linarith
    push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card ι)]
    field_simp
  rw [quadVar_diag, quadVar_diag, sum_advCoeff_sq, sum_advCoeff_sq, sq_decomp i w hn hw,
    sq_decomp i (uniformLoo i) hn hu]
  have h0 : ∑ j ∈ univ.erase i, (uniformLoo i j - 1 / ((Fintype.card ι : ℚ) - 1)) ^ 2 = 0 := by
    refine sum_eq_zero fun j hj => ?_
    simp [uniformLoo, ne_of_mem_erase hj]
  rw [h0]
  have hpos : 0 < ∑ j ∈ univ.erase i, (w j - 1 / ((Fintype.card ι : ℚ) - 1)) ^ 2 := by
    have hmem : j₀ ∈ univ.erase i := mem_erase.mpr ⟨hj₀, mem_univ _⟩
    have h1 : 0 < (w j₀ - 1 / ((Fintype.card ι : ℚ) - 1)) ^ 2 := by
      have : w j₀ - 1 / ((Fintype.card ι : ℚ) - 1) ≠ 0 := sub_ne_zero.mpr hne
      positivity
    exact lt_of_lt_of_le h1 (single_le_sum (fun j _ => sq_nonneg (w j - _)) hmem)
  nlinarith

/-- **GRPO is RLOO rescaled.** `rᵢ − mean = (G−1)/G · (rᵢ − mean of the others)`. -/
@[gaimua_req "GM-TOP-211" "GM-TOP-179"]
theorem grpo_eq_scaled_rloo (r : ι → ℚ) (i : ι) (hn : 2 ≤ Fintype.card ι) :
    r i - (∑ j, r j) / Fintype.card ι =
      ((Fintype.card ι : ℚ) - 1) / Fintype.card ι * (r i - (∑ j ∈ univ.erase i, r j) / ((Fintype.card ι : ℚ) - 1)) := by
  have h2 : (2 : ℚ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hG : (Fintype.card ι : ℚ) ≠ 0 := by linarith
  have hG1 : (Fintype.card ι : ℚ) - 1 ≠ 0 := by linarith
  rw [← add_sum_erase _ _ (mem_univ i)]
  field_simp
  ring

/-! ## The correlated chart (§36.13) -/

/-- Four rollouts, unit variances; the first two share a chart with correlation `ρ`. -/
def chartCov (ρ : ℚ) : Fin 4 → Fin 4 → ℚ := fun j k =>
  if j = k then 1 else if (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) then ρ else 0

/-- The weighted nerve at the first rollout: the shared-chart rollout up-weighted. -/
def chartNerve (ρ : ℚ) : Fin 4 → ℚ := ![0, ρ + (1 - ρ) / 3, (1 - ρ) / 3, (1 - ρ) / 3]

theorem chartNerve_sum (ρ : ℚ) : ∑ j ∈ univ.erase (0 : Fin 4), chartNerve ρ j = 1 := by
  rw [show (univ.erase (0 : Fin 4)) = {1, 2, 3} from by decide]
  simp [chartNerve]
  ring

def rlooFour : Fin 4 → ℚ := ![0, 1 / 3, 1 / 3, 1 / 3]

theorem rlooFour_eq : rlooFour = uniformLoo (0 : Fin 4) := by
  funext j
  fin_cases j <;> simp [rlooFour, uniformLoo] <;> norm_num

/-- **A nerve that beats RLOO.** Its variance is exactly `2ρ²/3` below RLOO's; strictly below for `ρ ≠ 0`. -/
@[gaimua_req "GM-TOP-162"]
theorem chart_nerve_beats_rloo (ρ : ℚ) :
    quadVar (chartCov ρ) (advCoeff 0 rlooFour) - quadVar (chartCov ρ) (advCoeff 0 (chartNerve ρ)) = 2 * ρ ^ 2 / 3 := by
  simp only [quadVar, Fin.sum_univ_four, chartCov, advCoeff, rlooFour, chartNerve]
  simp
  ring

@[gaimua_req "GM-TOP-162"]
theorem chart_nerve_strict (ρ : ℚ) (h : ρ ≠ 0) :
    quadVar (chartCov ρ) (advCoeff 0 (chartNerve ρ)) < quadVar (chartCov ρ) (advCoeff 0 rlooFour) := by
  have := chart_nerve_beats_rloo ρ
  have : 0 < 2 * ρ ^ 2 / 3 := by positivity
  linarith

/-- The fixture of §36.13 at `ρ = 4/5`: weights `(13/15, 1/15, 1/15)`, variances `28/75` against RLOO's `4/5`. -/
@[gaimua_req "GM-TOP-162"]
theorem chart_nerve_fixture :
    chartNerve (4 / 5) = ![0, 13 / 15, 1 / 15, 1 / 15] ∧
    quadVar (chartCov (4 / 5)) (advCoeff 0 (chartNerve (4 / 5))) = 28 / 75 ∧
    quadVar (chartCov (4 / 5)) (advCoeff 0 rlooFour) = 4 / 5 := by
  refine ⟨?_, ?_, ?_⟩
  · funext j; fin_cases j <;> simp [chartNerve] <;> norm_num
  · simp only [quadVar, Fin.sum_univ_four, chartCov, advCoeff, chartNerve]; simp; norm_num
  · simp only [quadVar, Fin.sum_univ_four, chartCov, advCoeff, rlooFour]; simp; norm_num

/-- The uniform weights fail the covariance condition here: the corrected row sums of the covariance of the other
rewards are not constant, which is why uniform weights may not be reported optimal (`F-ADV-UNIFORM-AS-OPTIMAL`). -/
@[gaimua_req "GM-TOP-162"]
theorem uniform_not_optimal_correlated :
    quadVar (chartCov (4 / 5)) (advCoeff 0 (chartNerve (4 / 5))) < quadVar (chartCov (4 / 5)) (advCoeff 0 (uniformLoo 0)) := by
  rw [← rlooFour_eq]
  exact chart_nerve_strict (4 / 5) (by norm_num)

end GaiMua.NerveBaselines
