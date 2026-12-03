module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Field.Rat
public import GaiMua.Core.Attack.Certified
public import GaiMua.Req

/-!
# The correspondence world: its shadow aligned with Mathlib (M4-1; M4-PLAN §1.2)

In the correspondence world (LT-C, the finite shape of Lefschetz's conjecture B) the shadow holds operators as
vectors of rationals (a matrix flattened), and the span obstruction is certified by a dual vector
(`GaiMua.Attack.checkSpan`). The Lean object is the ℚ-vector space `Fin n → ℚ` and Mathlib's span of the generators.

`span_align`: an accepted certificate proves that the target is not in Mathlib's `Submodule.span ℚ` of the
generators — the shadow's obstruction is a statement about the subspace itself, not about a list encoding of it.

The kernel service does not import this module (H6): it lives in the library and is audited with it.
-/

@[expose] public section

namespace GaiMua.Discover

open GaiMua.LinAlg Finset

/-- A shadow vector as an element of `Fin n → ℚ`. -/
def toFun (n : Nat) (v : Vec) : Fin n → ℚ := fun i => v.getD i 0

/-- The shadow's dot product is the sum over coordinates. -/
theorem dot_eq_sum : ∀ (n : Nat) (u v : Vec), u.length = n → v.length = n →
    dot u v = ∑ i : Fin n, toFun n u i * toFun n v i
  | 0, [], [], _, _ => by simp [dot]
  | n + 1, a :: u, b :: v, hu, hv => by
    rw [Fin.sum_univ_succ]
    simp only [dot, toFun, Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    rw [dot_eq_sum n u v (by simpa using hu) (by simpa using hv)]
    rfl
  | 0, _ :: _, _, hu, _ => by simp at hu
  | 0, [], _ :: _, _, hv => by simp at hv
  | _ + 1, [], _, hu, _ => by simp at hu
  | _ + 1, _ :: _, [], _, hv => by simp at hv

/-- The linear functional `x ↦ ⟨w, x⟩` on `Fin n → ℚ`. -/
noncomputable def pairing (n : Nat) (w : Vec) : (Fin n → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ i, toFun n w i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]

/-- **The span obstruction, about the subspace**: an accepted dual certificate proves that the target is not in
Mathlib's span of the generators. -/
@[gaimua_req "GM-TGD-002"]
theorem span_align (ks : List Vec) (n : Nat) (t w : Vec) (h : Attack.checkSpan ks n t w = true) :
    toFun n t ∉ Submodule.span ℚ (Set.range fun j : Fin ks.length => toFun n (ks.get j)) := by
  simp only [Attack.checkSpan, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hks, ht⟩, hw⟩, horth⟩, hne⟩ := h
  intro hmem
  have hle : Submodule.span ℚ (Set.range fun j : Fin ks.length => toFun n (ks.get j)) ≤
      LinearMap.ker (pairing n w) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hg : (ks.get j).length = n := hks _ (List.get_mem ks j)
    have := horth _ (List.get_mem ks j)
    rw [dot_eq_sum n _ _ hg hw] at this
    simp only [SetLike.mem_coe, LinearMap.mem_ker, pairing, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h0 := hle hmem
  simp only [LinearMap.mem_ker, pairing, LinearMap.coe_mk, AddHom.coe_mk] at h0
  apply hne
  rw [dot_eq_sum n t w ht hw, ← h0]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end GaiMua.Discover
