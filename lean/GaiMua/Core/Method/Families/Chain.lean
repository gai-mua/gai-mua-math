module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import GaiMua.Core.Method.Library

/-!
# The multiplicity-chain family (M4.5-4)

Stepanov's method obtains multiplicity by derivatives; over the integers, where there are none, the RH/GRH
formalization obtains it by a chain of theta lifts, each step raising a divisibility by one order (Alpöge's note,
items 8–10). The shared skeleton: `m` steps, each raising the order of vanishing at every point of `T` by at least
one, and a final object whose total order over `T` is at most `D` (a degree, a height). Then `m · |T| ≤ D`.

* `sound` (`[GM-MCL-001]`).
* `all_necessary` (`[GM-MCL-007]`): without the chain, orders stay `0`; without the size bound, `D = 0`.
* `polynomial_instance` — the toy instance in the world of polynomials: the derivatives of `(X - a)ᵐ` (orders
  `m - j` at `a`, read backwards as a chain) and its degree.
-/

@[expose] public section

namespace GaiMua.Method.Chain

open Finset

/-- An instance: the points, the length of the chain, the orders, the size. -/
structure Inst where
  T : Finset ℕ
  m : ℕ
  ord : ℕ → ℕ → ℕ
  D : ℕ

/-- Role 0: every step raises the order at every point by at least one. -/
def c0 (i : Inst) : Prop := ∀ j, j < i.m → ∀ a ∈ i.T, i.ord j a + 1 ≤ i.ord (j + 1) a
/-- Role 1: the total order of the final object is at most `D`. -/
def c1 (i : Inst) : Prop := ∑ a ∈ i.T, i.ord i.m a ≤ i.D

theorem ord_ge (i : Inst) (h : c0 i) (a : ℕ) (ha : a ∈ i.T) : ∀ j, j ≤ i.m → j ≤ i.ord j a
  | 0 => fun _ => Nat.zero_le _
  | j + 1 => fun hj => (Nat.succ_le_succ (ord_ge i h a ha j (by omega))).trans (h j (by omega) a ha)

/-- The chain skeleton. -/
def skeleton : Skeleton Inst where
  decl := Library.chain
  certs i := [c0 i, c1 i]
  certs_length _ := rfl
  concl i := i.m * i.T.card ≤ i.D
  sound i h := by
    obtain ⟨h0, h1⟩ := certified2.1 h
    calc i.m * i.T.card = ∑ _a ∈ i.T, i.m := by
          rw [sum_const]
          simp [mul_comm]
      _ ≤ ∑ a ∈ i.T, i.ord i.m a := sum_le_sum fun a ha => ord_ge i h0 a ha i.m le_rfl
      _ ≤ i.D := h1

/-- **Soundness of the multiplicity chain.** -/
@[gaimua_req "GM-MCL-001"]
theorem sound (i : Inst) (h : skeleton.Certified i) : i.m * i.T.card ≤ i.D := skeleton.apply i h

/-- **Every role of the multiplicity chain is necessary.** -/
@[gaimua_req "GM-MCL-007"]
theorem all_necessary : AllNecessary skeleton := by
  intro r
  match r with
  | ⟨0, _⟩ =>
    refine ⟨⟨{0}, 1, fun _ _ => 0, 0⟩, fun r' hr => ?_, by simp [skeleton]⟩
    match r' with
    | ⟨0, _⟩ => exact absurd rfl hr
    | ⟨1, _⟩ => exact show c1 _ by simp [c1]
  | ⟨1, _⟩ =>
    refine ⟨⟨{0}, 1, fun j _ => j, 0⟩, fun r' hr => ?_, by simp [skeleton]⟩
    match r' with
    | ⟨0, _⟩ => exact show c0 _ from fun j _ a _ => le_rfl
    | ⟨1, _⟩ => exact absurd rfl hr

/-- **The toy instance (polynomials):** the chain of orders `j ↦ j` at one point, of length `m`, with final size `m` —
the vanishing orders of the derivatives of `(X - a)ᵐ` read from the top — certifies `m · 1 ≤ m`. -/
theorem polynomial_instance (m : ℕ) : m * ({0} : Finset ℕ).card ≤ m :=
  sound ⟨{0}, m, fun j _ => j, m⟩ ((skeleton.certified_iff _).2 fun r => by
    match r with
    | ⟨0, _⟩ => exact show c0 _ from fun j _ a _ => le_rfl
    | ⟨1, _⟩ => exact show c1 _ by simp [c1])

end GaiMua.Method.Chain
