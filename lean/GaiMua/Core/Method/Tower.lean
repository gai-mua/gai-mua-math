module

public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import GaiMua.Req

/-!
# Amplifiers, towers and averages over a family (E6)

Templates for the planner and for the coverings and rising-sea events of the engine: each is a theorem, registered in
`GaiMua.Core.Method.Catalogue` with the remedies of the exponent ledger that it realises.

* `tower_limit_bound` — a bound uniform along a tower passes to the limit (as `𝔽_{qⁿ}/𝔽_q` in the function-field
  proof: one bound for every `n`).
* `smoothBelow`, `smoothBelow_iff`, `exists_smooth` — a degree `d` with `d + 1` divisible by every prime up to `Y`, a
  finite and decidable condition (the highly reducible degree of a tower, as the pair of auxiliary primes of the
  external argument asks), and its existence for every `Y`.
* `exists_ge_average` — a lower bound for the average over a family gives a member of the family above it.
* `seesaw` — exchanging the two sums of a double sum over finite families.
-/

@[expose] public section

open Filter Topology Finset

namespace GaiMua.Method.Tower

/-- **A bound uniform along a tower passes to the limit.** -/
@[gaimua_req "GM-MCL-015"]
theorem tower_limit_bound (a : ℕ → ℝ) (L B : ℝ) (h : ∀ n, a n ≤ B) (hlim : Tendsto a atTop (𝓝 L)) : L ≤ B :=
  le_of_tendsto' hlim h

/-- `d + 1` is divisible by every prime up to `Y` (decidable). -/
def smoothBelow (d Y : ℕ) : Bool := (List.range (Y + 1)).all fun p => !decide p.Prime || decide (p ∣ d + 1)

@[gaimua_req "GM-MCL-015"]
theorem smoothBelow_iff (d Y : ℕ) : smoothBelow d Y = true ↔ ∀ p ≤ Y, p.Prime → p ∣ d + 1 := by
  simp only [smoothBelow, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro h p hp hpr
    rcases h p (by omega) with h1 | h1
    · exact absurd hpr h1
    · exact h1
  · intro h p hp
    by_cases hpr : p.Prime
    · exact Or.inr (h p (by omega) hpr)
    · exact Or.inl hpr

/-- **A highly reducible degree exists below every bound**: `d = Y! − 1`. -/
@[gaimua_req "GM-MCL-015"]
theorem exists_smooth (Y : ℕ) : ∃ d, ∀ p ≤ Y, p.Prime → p ∣ d + 1 := by
  refine ⟨Y.factorial - 1, fun p hp hpr => ?_⟩
  rw [Nat.sub_add_cancel (Nat.factorial_pos Y)]
  exact Nat.dvd_factorial hpr.pos hp

/-- The degree `29`: `30 = 2 · 3 · 5`. -/
theorem smooth_29 : smoothBelow 29 5 = true := by decide

/-- **A lower bound for the average over a family gives a good member.** -/
@[gaimua_req "GM-MCL-015"]
theorem exists_ge_average {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ) (c : ℝ)
    (h : (s.card : ℝ) * c ≤ ∑ i ∈ s, g i) : ∃ i ∈ s, c ≤ g i := by
  apply Finset.exists_le_of_sum_le hs
  simpa [Finset.sum_const, nsmul_eq_mul] using h

/-- **Seesaw**: the two sums of a finite double sum exchange. -/
@[gaimua_req "GM-MCL-015"]
theorem seesaw {ι κ M : Type*} [AddCommMonoid M] (s : Finset ι) (t : Finset κ) (f : ι → κ → M) :
    ∑ i ∈ s, ∑ j ∈ t, f i j = ∑ j ∈ t, ∑ i ∈ s, f i j :=
  Finset.sum_comm

end GaiMua.Method.Tower
