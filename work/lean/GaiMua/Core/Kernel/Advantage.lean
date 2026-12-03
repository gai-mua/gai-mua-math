module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import GaiMua.Req

/-!
# The group-relative advantage is the graph Laplacian of the complete graph (Chapter 36)

For `n` rewards `r : Fin n → ℚ` of one prompt group, the group-relative advantage subtracts the group mean. It equals
`1/n` times the Laplacian of the complete graph on the group applied to `r`, the identity that Chapter 36 uses to
read the advantage as a degree-zero quantity on the rollout nerve (S02 §1.2.4). The normalisation by a standard
deviation, where a method uses one, is a separate scalar and is not part of this identity.
-/

@[expose] public section

open Finset BigOperators

namespace GaiMua

/-- The Laplacian of the complete graph on `Fin n`, applied to `r`, at vertex `i`. -/
def laplacianComplete {n : ℕ} (r : Fin n → ℚ) (i : Fin n) : ℚ :=
  ∑ j ∈ univ.erase i, (r i - r j)

/-- The group-relative advantage: the reward minus the group mean. -/
def advantage {n : ℕ} (r : Fin n → ℚ) (i : Fin n) : ℚ :=
  r i - (∑ j, r j) / n

theorem laplacianComplete_eq {n : ℕ} (r : Fin n → ℚ) (i : Fin n) :
    laplacianComplete r i = n * r i - ∑ j, r j := by
  unfold laplacianComplete
  have hsum : ∑ j ∈ univ.erase i, r j = (∑ j, r j) - r i := by
    rw [← Finset.sum_erase_add univ r (Finset.mem_univ i)]; ring
  have hcard : ((univ.erase i).card : ℚ) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos i)
    push_cast [Nat.cast_sub this]; ring
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hsum]
  ring

/-- The advantage is `1/n` times the complete-graph Laplacian applied to the rewards. -/
@[gaimua_req "GM-TOP-161"]
theorem advantage_eq_laplacian {n : ℕ} (r : Fin n → ℚ) (i : Fin n) :
    advantage r i = laplacianComplete r i / n := by
  have hn : (n : ℚ) ≠ 0 := by
    have : 0 < n := Fin.pos i
    exact_mod_cast this.ne'
  rw [laplacianComplete_eq, advantage]
  field_simp

end GaiMua
