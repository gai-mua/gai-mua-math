module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import GaiMua.Req

/-!
# Campaign K4-L: certified intervals for a weighted Chebyshev sum with nonnegative coefficients (M2.6)

The object, declared here (a reading of the first layer of the external argument, `RH/ANALYSIS.md` §1.1, status `S`):
a set of Dirichlet characters closed under inversion with weights `w ≥ 0` such that the coefficients
`c(n) = 1 + Σ_ψ w(ψ) Re ψ(n)` are nonnegative, and the smoothed weighted Chebyshev sum

  `G(y) = Σ_{n ≤ y} Λ(n) c(n) (y/n − 1) = Σ_{p^k ≤ y} log p · c(p^k) (y/p^k − 1)`.

Its Dirichlet series has nonnegative coefficients, so Landau's theorem applies to it (E4, literature input `Landau`;
its finite truncation is proved in `GaiMua.Method.Converters`). The campaign certifies `G(y)` on a frozen range.

* `log_one_sub_mem` — `log (1 − x)` lies in a rational interval computed from `n` terms of its series, for `|x| < 1`
  (from Mathlib's `Real.abs_log_sub_add_sum_range_le`).
* `log_nat_mem` — `log p` lies in `[logLo p, logHi p]`: `p = 2^m (1 − x)` with `|x| ≤ 1/2`, Mathlib's bounds for
  `log 2`, and the series; a fallback `[0, p]` makes the statement unconditional.
* `G_mem` — `G(y)` lies in `[GLo y, GHi y]`, rationals the kernel computes (`K4LInstances`).

The frozen set: the trivial character with weight `1`, `χ₋₄` and `χ₋₃` with weight `1/4` each, and the pair of
quartic characters modulo `5`, `χ₅` and `χ̄₅`, with weight `1/4` each (so `c(n) ≥ 1 − 1/4 − 1/4 − 1/2 = 0`).
-/

@[expose] public section

open Finset Real

namespace GaiMua.Campaigns.K4L

/-! ## Certified logarithms -/

/-- `Σ_{i<n} x^{i+1}/(i+1)`. -/
def series (x : ℚ) (n : ℕ) : ℚ := ∑ i ∈ range n, x ^ (i + 1) / (i + 1)

def tail (x : ℚ) (n : ℕ) : ℚ := |x| ^ (n + 1) / (1 - |x|)

theorem series_cast (x : ℚ) (n : ℕ) : ((series x n : ℚ) : ℝ) = ∑ i ∈ range n, (x : ℝ) ^ (i + 1) / (i + 1) := by
  simp [series]

/-- **`log (1 − x)` in a rational interval.** -/
@[gaimua_req "GM-MCL-029"]
theorem log_one_sub_mem (x : ℚ) (hx : |x| < 1) (n : ℕ) :
    ((-series x n - tail x n : ℚ) : ℝ) ≤ log (1 - x) ∧ log (1 - (x : ℝ)) ≤ ((-series x n + tail x n : ℚ) : ℝ) := by
  have hx' : |(x : ℝ)| < 1 := by exact_mod_cast hx
  have h := Real.abs_log_sub_add_sum_range_le hx' n
  rw [← series_cast] at h
  have ht : ((tail x n : ℚ) : ℝ) = |(x : ℝ)| ^ (n + 1) / (1 - |(x : ℝ)|) := by simp [tail]
  rw [← ht] at h
  push_cast
  constructor <;> [linarith [(abs_le.1 h).1]; linarith [(abs_le.1 h).2]]

def log2Lo : ℚ := 6931471803 / 10000000000
def log2Hi : ℚ := 6931471808 / 10000000000

theorem log2_mem : (log2Lo : ℝ) < log 2 ∧ log 2 < (log2Hi : ℝ) := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor
  · have : ((log2Lo : ℚ) : ℝ) = 0.6931471803 := by norm_num [log2Lo]
    rw [this]; exact h1
  · have : ((log2Hi : ℚ) : ℝ) = 0.6931471808 := by norm_num [log2Hi]
    rw [this]; exact h2

/-- The exponent `m` with `p = 2^m (1 − x)` and `|x| ≤ 1/2`. -/
def expo (p : ℕ) : ℕ := if 2 * p ≤ 3 * 2 ^ Nat.log 2 p then Nat.log 2 p else Nat.log 2 p + 1

def xOf (p : ℕ) : ℚ := 1 - (p : ℚ) / 2 ^ expo p

def terms : ℕ := 36

def logLo (p : ℕ) : ℚ := if |xOf p| < 1 then expo p * log2Lo + (-series (xOf p) terms - tail (xOf p) terms) else 0
def logHi (p : ℕ) : ℚ := if |xOf p| < 1 then expo p * log2Hi + (-series (xOf p) terms + tail (xOf p) terms) else p

/-- **`log p` in `[logLo p, logHi p]`** for every `p ≥ 1`. -/
@[gaimua_req "GM-MCL-029"]
theorem log_nat_mem (p : ℕ) (hp : 1 ≤ p) : (logLo p : ℝ) ≤ log p ∧ log p ≤ (logHi p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  unfold logLo logHi
  split_ifs with hx
  · have hsplit : log (p : ℝ) = expo p * log 2 + log (1 - (xOf p : ℝ)) := by
      have h2 : (0 : ℝ) < 2 ^ expo p := by positivity
      have hy : (1 - (xOf p : ℝ)) = (p : ℝ) / 2 ^ expo p := by simp [xOf]
      rw [hy, Real.log_div hp0.ne' h2.ne', Real.log_pow]
      ring
    obtain ⟨l1, l2⟩ := log_one_sub_mem (xOf p) hx terms
    obtain ⟨t1, t2⟩ := log2_mem
    have hm : (0 : ℝ) ≤ expo p := Nat.cast_nonneg _
    rw [hsplit]
    push_cast at l1 l2 ⊢
    constructor <;> nlinarith
  · constructor
    · simpa using Real.log_nonneg (by exact_mod_cast hp : (1 : ℝ) ≤ p)
    · have := Real.log_le_sub_one_of_pos hp0
      push_cast; linarith

/-! ## The weighted Chebyshev sum -/

/-- `Re χ₋₄(n)`. -/
def chi4 (n : ℕ) : ℚ := match n % 4 with | 1 => 1 | 3 => -1 | _ => 0
/-- `Re χ₋₃(n)`. -/
def chi3 (n : ℕ) : ℚ := match n % 3 with | 1 => 1 | 2 => -1 | _ => 0
/-- `Re χ₅(n) = Re χ̄₅(n)` for the quartic character with `χ₅(2) = i`. -/
def chi5re (n : ℕ) : ℚ := match n % 5 with | 1 => 1 | 4 => -1 | _ => 0

/-- `c(n) = 1 + (1/4) χ₋₄ + (1/4) χ₋₃ + (1/4)(χ₅ + χ̄₅)`, real. -/
def coeff (n : ℕ) : ℚ := 1 + chi4 n / 4 + chi3 n / 4 + 2 * chi5re n / 4

theorem chi4_le (n : ℕ) : -1 ≤ chi4 n := by unfold chi4; split <;> norm_num
theorem chi3_le (n : ℕ) : -1 ≤ chi3 n := by unfold chi3; split <;> norm_num
theorem chi5_le (n : ℕ) : -1 ≤ chi5re n := by unfold chi5re; split <;> norm_num

/-- **The coefficients are nonnegative** (so Landau's theorem applies to the Dirichlet series). -/
@[gaimua_req "GM-MCL-029"]
theorem coeff_nonneg (n : ℕ) : 0 ≤ coeff n := by
  have := chi4_le n; have := chi3_le n; have := chi5_le n
  unfold coeff; linarith

/-- The rational weight of `log p` in `G(y)`: `Σ_{k ≥ 1, p^k ≤ y} c(p^k)(y/p^k − 1)` (for `p ≥ 2`, `p^k ≤ y` forces
`k ≤ log₂ y`, the range of the sum). -/
def weight (y p : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 (Nat.log 2 y), if p ^ k ≤ y then coeff (p ^ k) * ((y : ℚ) / p ^ k - 1) else 0

def primesUpTo (y : ℕ) : Finset ℕ := (range (y + 1)).filter Nat.Prime

/-- `G(y) = Σ_{p ≤ y} weight(y, p) log p`. -/
noncomputable def G (y : ℕ) : ℝ := ∑ p ∈ primesUpTo y, (weight y p : ℝ) * log p

theorem weight_nonneg (y p : ℕ) (hp : 1 ≤ p) : 0 ≤ weight y p := by
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs with h
  · refine mul_nonneg (coeff_nonneg _) ?_
    have hpk : (0 : ℚ) < (p : ℚ) ^ k := by positivity
    rw [sub_nonneg, le_div_iff₀ hpk, one_mul]
    exact_mod_cast h
  · exact le_rfl

/-- Outward rounding to the grid `2^-64`, so that the kernel adds numbers of bounded size. -/
def den : ℕ := 2 ^ 64
def roundDown (q : ℚ) : ℚ := (⌊q * den⌋ : ℚ) / den
def roundUp (q : ℚ) : ℚ := (⌈q * den⌉ : ℚ) / den

theorem roundDown_le (q : ℚ) : roundDown q ≤ q := by
  have h : (0 : ℚ) < den := by unfold den; positivity
  unfold roundDown
  rw [div_le_iff₀ h]
  exact Int.floor_le _

theorem le_roundUp (q : ℚ) : q ≤ roundUp q := by
  have h : (0 : ℚ) < den := by unfold den; positivity
  unfold roundUp
  rw [le_div_iff₀ h]
  exact Int.le_ceil _

def GLo (y : ℕ) : ℚ := ∑ p ∈ primesUpTo y, roundDown (weight y p * logLo p)
def GHi (y : ℕ) : ℚ := ∑ p ∈ primesUpTo y, roundUp (weight y p * logHi p)

/-- **`G(y)` in a rational interval the kernel computes.** -/
@[gaimua_req "GM-MCL-029"]
theorem G_mem (y : ℕ) : (GLo y : ℝ) ≤ G y ∧ G y ≤ (GHi y : ℝ) := by
  have hmem : ∀ p ∈ primesUpTo y, 1 ≤ p := fun p hp => (Finset.mem_filter.1 hp).2.one_lt.le
  simp only [GLo, GHi, G, Rat.cast_sum]
  constructor
  · refine Finset.sum_le_sum fun p hp => ?_
    have hw : (0 : ℝ) ≤ weight y p := by exact_mod_cast weight_nonneg y p (hmem p hp)
    have hr : ((roundDown (weight y p * logLo p) : ℚ) : ℝ) ≤ ((weight y p * logLo p : ℚ) : ℝ) := by
      exact_mod_cast roundDown_le _
    rw [Rat.cast_mul] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left (log_nat_mem p (hmem p hp)).1 hw)
  · refine Finset.sum_le_sum fun p hp => ?_
    have hw : (0 : ℝ) ≤ weight y p := by exact_mod_cast weight_nonneg y p (hmem p hp)
    have hr : ((weight y p * logHi p : ℚ) : ℝ) ≤ ((roundUp (weight y p * logHi p) : ℚ) : ℝ) := by
      exact_mod_cast le_roundUp _
    rw [Rat.cast_mul] at hr
    exact (mul_le_mul_of_nonneg_left (log_nat_mem p (hmem p hp)).2 hw).trans hr

end GaiMua.Campaigns.K4L
