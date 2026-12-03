module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Rat.Init
public import GaiMua.Core.Method.Library

/-!
# The auxiliary-function family (the polynomial method, in linear-algebraic form)

The candidate auxiliary objects of bounded size form a finite-dimensional space `V` of dimension `N` (polynomials of
bounded degree, functions with poles bounded by a divisor, integer polynomials in a box); the vanishing conditions
are a linear map `ev : V → W` with one coordinate of `W` per condition, `c` of them, multiplicities counted; and the
world supplies a **size principle**: a nonzero object of bounded size cannot satisfy every condition. Then `N ≤ c`.
Read the other way — the **existence mode**, Siegel's lemma in its linear form — if `c < N`, some nonzero object
satisfies every condition (`exists_aux`). Stepanov's method uses both: the existence mode builds an auxiliary
function vanishing to high order at every rational point, and the size principle (a function of degree `D` has at
most `D` zeros with multiplicity) turns the vanishing into a count. Dvir's Kakeya bound uses the counting mode with
a size principle from the lines of the set.

* `sound` (`[GM-MCL-001]`), `exists_aux` (the existence mode).
* `necessary_auxiliary`, `necessary_vanishing`, `necessary_size` (`[GM-MCL-007]`): in the rational world, each role
  dropped admits an instance with the other two certified and `N > c`.
-/

@[expose] public section

namespace GaiMua.Method.AuxFunction

universe u v w

variable (K : Type u) (V : Type v) (W : Type w) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- An instance: the condition map and the two counts. -/
structure Inst where
  ev : V →ₗ[K] W
  N : ℕ
  c : ℕ

variable {K V W}

/-- Role 0: the auxiliary space is finite-dimensional of dimension `N`. -/
def a0 (i : Inst K V W) : Prop := FiniteDimensional K V ∧ Module.finrank K V = i.N
/-- Role 1: the condition space is finite-dimensional of dimension `c`. -/
def a1 (i : Inst K V W) : Prop := FiniteDimensional K W ∧ Module.finrank K W = i.c
/-- Role 2: the size principle — only the zero object satisfies every condition. -/
def a2 (i : Inst K V W) : Prop := ∀ v, i.ev v = 0 → v = 0

/-- The core of the counting mode: an injective condition map bounds the dimension by the number of conditions. -/
theorem core (ev : V →ₗ[K] W) [FiniteDimensional K W] (h : ∀ v, ev v = 0 → v = 0) :
    Module.finrank K V ≤ Module.finrank K W :=
  LinearMap.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero ev).2 h)

/-- **The existence mode (Siegel's lemma, linear form).** Fewer conditions than the dimension of the auxiliary space:
some nonzero auxiliary object satisfies every condition. -/
@[gaimua_req "GM-MCL-001"]
theorem exists_aux [FiniteDimensional K V] [FiniteDimensional K W] (ev : V →ₗ[K] W)
    (h : Module.finrank K W < Module.finrank K V) : ∃ v, v ≠ 0 ∧ ev v = 0 := by
  obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := ev) h)
  exact ⟨v, hne, hv⟩

variable (K V W) in
/-- The auxiliary-function skeleton over a field. -/
def skeleton : Skeleton (Inst K V W) where
  decl := Library.auxFunction
  certs i := [a0 i, a1 i, a2 i]
  certs_length _ := rfl
  concl i := i.N ≤ i.c
  sound i h := by
    obtain ⟨⟨_, hN⟩, ⟨hW, hc⟩, hs⟩ := certified3.1 h
    rw [← hN, ← hc]
    exact core i.ev hs

/-- **Soundness of the auxiliary-function method** (counting mode). -/
@[gaimua_req "GM-MCL-001"]
theorem sound (i : Inst K V W) (h : (skeleton K V W).Certified i) : i.N ≤ i.c := (skeleton K V W).apply i h

/-- Role 0 cannot be dropped: `ev = id` on `ℚ`, `N = 5`, `c = 1`. -/
@[gaimua_req "GM-MCL-007"]
theorem necessary_auxiliary : (skeleton ℚ ℚ ℚ).Necessary ((skeleton ℚ ℚ ℚ).role 0) := by
  refine ⟨⟨LinearMap.id, 5, 1⟩, fun r' hr => ?_, fun h => by simp [skeleton] at h⟩
  match r' with
  | ⟨0, _⟩ => exact absurd rfl hr
  | ⟨1, _⟩ => exact show a1 _ from ⟨inferInstance, Module.finrank_self ℚ⟩
  | ⟨2, _⟩ => exact show a2 _ from fun v hv => hv

/-- Role 1 cannot be dropped: `ev = id` on `ℚ`, `N = 1`, `c = 0`. -/
@[gaimua_req "GM-MCL-007"]
theorem necessary_vanishing : (skeleton ℚ ℚ ℚ).Necessary ((skeleton ℚ ℚ ℚ).role 1) := by
  refine ⟨⟨LinearMap.id, 1, 0⟩, fun r' hr => ?_, fun h => by simp [skeleton] at h⟩
  match r' with
  | ⟨0, _⟩ => exact show a0 _ from ⟨inferInstance, Module.finrank_self ℚ⟩
  | ⟨1, _⟩ => exact absurd rfl hr
  | ⟨2, _⟩ => exact show a2 _ from fun v hv => hv

/-- Role 2 cannot be dropped: the zero map from `ℚ²` to `ℚ`, `N = 2`, `c = 1`. -/
@[gaimua_req "GM-MCL-007"]
theorem necessary_size : (skeleton ℚ (Fin 2 → ℚ) ℚ).Necessary ((skeleton ℚ (Fin 2 → ℚ) ℚ).role 2) := by
  refine ⟨⟨0, 2, 1⟩, fun r' hr => ?_, fun h => by simp [skeleton] at h⟩
  match r' with
  | ⟨0, _⟩ => exact show a0 _ from ⟨inferInstance, by simp⟩
  | ⟨1, _⟩ => exact show a1 _ from ⟨inferInstance, Module.finrank_self ℚ⟩
  | ⟨2, _⟩ => exact absurd rfl hr

end GaiMua.Method.AuxFunction
