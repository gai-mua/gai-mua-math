module

public import GaiMua.Core.Base.Motivic
public import GaiMua.Core.Base.ModFour
public import GaiMua.Core.Method.Library

/-!
# The three skeleton families of route M (M4.5-8; `work/m5/ROUTE-M.md` §4)

* `motivic.domination` (`Domination`): an operator to a variety where B holds, composing algebraic operators back
  into algebraic ones, invertible after transposition and intertwining the dual Lefschetz operators, gives B
  (`GaiMua.Base.Motivic.domination`).
* `polarization.lift` (`Lift`): positivity carried along an embedding that scales the forms
  (`GaiMua.Base.Motivic.positivity_lift`).
* `local.window` (`Window`): `s₋ ≡ 0 (mod 4)` on a form whose known part is positive and whose unknown block has rank
  at most 3 makes the block positive (`GaiMua.Base.ModFour.window_definite`).

Each with its soundness (`[GM-MCL-001]`) and a negative control for every role (`[GM-MCL-007]`).
-/

@[expose] public section

namespace GaiMua.Method

open GaiMua.Base.WeilCohomology GaiMua.Base.Motivic GaiMua.Base.ModFour GaiMua.Discover

/-! ## `motivic.domination` -/

namespace Domination

/-- An instance: two Weil structures over `ℚ`, the first finite-dimensional, and the two operators. -/
structure Inst where
  X : Weil ℚ
  Y : Weil ℚ
  fd : FiniteDimensional ℚ X.H
  Γ : X.H →ₗ[ℚ] Y.H
  Γt : Y.H →ₗ[ℚ] X.H

def c0 (i : Inst) : Prop := ∀ u ∈ i.Y.Alg, i.Γt ∘ₗ u ∘ₗ i.Γ ∈ i.X.Alg
def c1 (i : Inst) : Prop := IsUnit (i.Γt ∘ₗ i.Γ : Module.End ℚ i.X.H)
def c2 (i : Inst) : Prop := i.Y.Λ ∘ₗ i.Γ = i.Γ ∘ₗ i.X.Λ
def c3 (i : Inst) : Prop := B i.Y

/-- The motivic-domination skeleton. -/
def skeleton : Skeleton Inst where
  decl := Library.domination
  certs i := [c0 i, c1 i, c2 i, c3 i]
  certs_length _ := rfl
  concl i := B i.X
  sound i h := by
    obtain ⟨h0, h1, h2, h3⟩ := certified4.1 h
    have := i.fd
    exact domination i.X i.Y i.Γ i.Γt h0 h1 h2 h3

/-- **Soundness of motivic domination.** -/
@[gaimua_req "GM-MCL-001"]
theorem sound (i : Inst) (h : skeleton.Certified i) : B i.X := skeleton.apply i h

/-- The projection onto the first coordinate of `ℚ²`. -/
def P : Module.End ℚ (Fin 2 → ℚ) := LinearMap.single ℚ (fun _ => ℚ) 0 ∘ₗ LinearMap.proj 0

theorem P_not_scalar : P ∉ (⊥ : Subalgebra ℚ (Module.End ℚ (Fin 2 → ℚ))) := by
  intro h
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp h
  have e0 := congrFun (LinearMap.congr_fun hc (Pi.single 0 1)) 0
  have e1 := congrFun (LinearMap.congr_fun hc (Pi.single 1 1)) 1
  simp [P, Module.algebraMap_end_apply] at e0 e1
  rw [e1] at e0
  exact zero_ne_one e0

/-- A structure where B fails: scalars only, `L = 1`, `Λ = P`. -/
abbrev Xbad : Weil ℚ := { H := Fin 2 → ℚ, Alg := ⊥, L := 1, Λ := P, L_alg := Subalgebra.one_mem _ }
/-- The same `Λ`, every operator algebraic. -/
abbrev Ytop : Weil ℚ := { H := Fin 2 → ℚ, Alg := ⊤, L := 1, Λ := P, L_alg := Subalgebra.one_mem _ }
/-- Scalars only and `Λ = 0`. -/
abbrev Yzero : Weil ℚ := { H := Fin 2 → ℚ, Alg := ⊥, L := 1, Λ := 0, L_alg := Subalgebra.one_mem _ }

theorem not_B_Xbad : ¬ B Xbad := P_not_scalar

/-- **The Weil axioms alone do not give B** (certified no-go for E7): on `ℚ²` with only the scalars algebraic and
`L = 1`, the declared `Λ = P` is not algebraic. Any route to B must bring geometric correspondences into the world; the
stand-in "the abstract structure forces `Λ` to be a polynomial in `L`" is pruned. -/
@[gaimua_req "GM-MCL-016"]
theorem nogo_axioms_alone : ∃ W : Weil.{0, 0} ℚ, FiniteDimensional ℚ W.H ∧ ¬ B W :=
  ⟨Xbad, inferInstanceAs (FiniteDimensional ℚ (Fin 2 → ℚ)), not_B_Xbad⟩

/-- The identity of `ℚ²`. -/
abbrev I2 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) := LinearMap.id

theorem unit_I2 : IsUnit (I2 ∘ₗ I2 : Module.End ℚ (Fin 2 → ℚ)) := isUnit_one

/-- **Every role of motivic domination is necessary.** -/
@[gaimua_req "GM-MCL-007"]
theorem all_necessary : AllNecessary skeleton := by
  intro r
  match r with
  | ⟨0, _⟩ =>
    refine ⟨⟨Xbad, Ytop, inferInstanceAs (FiniteDimensional ℚ (Fin 2 → ℚ)), I2, I2⟩,
      fun r' hr => ?_, not_B_Xbad⟩
    match r' with
    | ⟨0, _⟩ => exact absurd rfl hr
    | ⟨1, _⟩ => exact show c1 _ from unit_I2
    | ⟨2, _⟩ => exact show c2 _ from rfl
    | ⟨3, _⟩ => exact show c3 _ from (Algebra.mem_top : P ∈ (⊤ : Subalgebra ℚ (Module.End ℚ (Fin 2 → ℚ))))
  | ⟨1, _⟩ =>
    refine ⟨⟨Xbad, Ytop, inferInstanceAs (FiniteDimensional ℚ (Fin 2 → ℚ)), 0, 0⟩, fun r' hr => ?_, not_B_Xbad⟩
    match r' with
    | ⟨0, _⟩ => exact show c0 _ from fun u _ => by simp
    | ⟨1, _⟩ => exact absurd rfl hr
    | ⟨2, _⟩ => exact show c2 _ from LinearMap.ext fun _ => by simp
    | ⟨3, _⟩ => exact show c3 _ from (Algebra.mem_top : P ∈ (⊤ : Subalgebra ℚ (Module.End ℚ (Fin 2 → ℚ))))
  | ⟨2, _⟩ =>
    refine ⟨⟨Xbad, Yzero, inferInstanceAs (FiniteDimensional ℚ (Fin 2 → ℚ)), I2, I2⟩,
      fun r' hr => ?_, not_B_Xbad⟩
    match r' with
    | ⟨0, _⟩ => exact show c0 _ from fun u hu => by simpa [I2] using hu
    | ⟨1, _⟩ => exact show c1 _ from unit_I2
    | ⟨2, _⟩ => exact absurd rfl hr
    | ⟨3, _⟩ => exact show c3 _ from (⊥ : Subalgebra ℚ (Module.End ℚ (Fin 2 → ℚ))).zero_mem
  | ⟨3, _⟩ =>
    refine ⟨⟨Xbad, Xbad, inferInstanceAs (FiniteDimensional ℚ (Fin 2 → ℚ)), I2, I2⟩,
      fun r' hr => ?_, not_B_Xbad⟩
    match r' with
    | ⟨0, _⟩ => exact show c0 _ from fun u hu => by simpa [I2] using hu
    | ⟨1, _⟩ => exact show c1 _ from unit_I2
    | ⟨2, _⟩ => exact show c2 _ from rfl
    | ⟨3, _⟩ => exact absurd rfl hr

/-- **Nonempty instance (G-NONVACUOUS):** `ℚ²` with every operator algebraic dominates itself. -/
theorem nonvacuous : skeleton.Certified ⟨Ytop, Ytop, inferInstanceAs (FiniteDimensional ℚ (Fin 2 → ℚ)), I2, I2⟩ :=
  certified4.2 ⟨fun _ _ => Algebra.mem_top, unit_I2, rfl,
    (Algebra.mem_top : P ∈ (⊤ : Subalgebra ℚ (Module.End ℚ (Fin 2 → ℚ))))⟩

end Domination

/-! ## `polarization.lift` -/

namespace Lift

/-- An instance on the real line: two forms, an embedding and a scale. -/
structure Inst where
  bX : ℝ → ℝ → ℝ
  bY : ℝ → ℝ → ℝ
  Φ : ℝ →ₗ[ℝ] ℝ
  c : ℝ

def c0 (i : Inst) : Prop := Function.Injective i.Φ
def c1 (i : Inst) : Prop := 0 < i.c ∧ ∀ x, i.bY (i.Φ x) (i.Φ x) = i.c * i.bX x x
def c2 (i : Inst) : Prop := ∀ y, y ≠ 0 → 0 < i.bY y y

/-- The polarization-lift skeleton. -/
def skeleton : Skeleton Inst where
  decl := Library.polarizationLift
  certs i := [c0 i, c1 i, c2 i]
  certs_length _ := rfl
  concl i := ∀ x, x ≠ 0 → 0 < i.bX x x
  sound i h := by
    obtain ⟨h0, ⟨hc, hs⟩, h2⟩ := certified3.1 h
    exact positivity_lift i.bX i.bY i.Φ h0 i.c hc hs h2

/-- **Soundness of the polarization lift.** -/
@[gaimua_req "GM-MCL-001"]
theorem sound (i : Inst) (h : skeleton.Certified i) : ∀ x, x ≠ 0 → 0 < i.bX x x := skeleton.apply i h

/-- **Every role of the polarization lift is necessary.** -/
@[gaimua_req "GM-MCL-007"]
theorem all_necessary : AllNecessary skeleton := by
  intro r
  match r with
  | ⟨0, _⟩ =>
    refine ⟨⟨fun _ _ => 0, fun x y => x * y, 0, 1⟩, fun r' hr => ?_, fun h => by simpa using h 1 one_ne_zero⟩
    match r' with
    | ⟨0, _⟩ => exact absurd rfl hr
    | ⟨1, _⟩ => exact show c1 _ from ⟨one_pos, fun x => by simp⟩
    | ⟨2, _⟩ => exact show c2 _ from fun y hy => mul_self_pos.mpr hy
  | ⟨1, _⟩ =>
    refine ⟨⟨fun x y => -(x * y), fun x y => x * y, LinearMap.id, 1⟩, fun r' hr => ?_,
      fun h => by have := h 1 one_ne_zero; norm_num at this⟩
    match r' with
    | ⟨0, _⟩ => exact show c0 _ from fun _ _ h => h
    | ⟨1, _⟩ => exact absurd rfl hr
    | ⟨2, _⟩ => exact show c2 _ from fun y hy => mul_self_pos.mpr hy
  | ⟨2, _⟩ =>
    refine ⟨⟨fun x y => -(x * y), fun x y => -(x * y), LinearMap.id, 1⟩, fun r' hr => ?_,
      fun h => by have := h 1 one_ne_zero; norm_num at this⟩
    match r' with
    | ⟨0, _⟩ => exact show c0 _ from fun _ _ h => h
    | ⟨1, _⟩ => exact show c1 _ from ⟨one_pos, fun x => by simp⟩
    | ⟨2, _⟩ => exact absurd rfl hr

/-- **Nonempty instance (G-NONVACUOUS):** the square on `ℝ` lifted along the identity. -/
theorem nonvacuous : skeleton.Certified ⟨fun x y => x * y, fun x y => x * y, LinearMap.id, 1⟩ :=
  certified3.2 ⟨fun _ _ h => h, ⟨one_pos, fun x => by simp⟩, fun y hy => mul_self_pos.mpr hy⟩

end Lift

/-! ## `local.window` -/

namespace Window

/-- An instance: the known part and the unknown block of a diagonal form. -/
structure Inst where
  w : List ℤ
  u : List ℤ

def c0 (i : Inst) : Prop := ∀ a ∈ i.w, 0 < a
def c1 (i : Inst) : Prop := i.u.length ≤ 3
def c2 (i : Inst) : Prop := negs (i.w ++ i.u) % 4 = 0

/-- The window skeleton. -/
def skeleton : Skeleton Inst where
  decl := Library.window
  certs i := [c0 i, c1 i, c2 i]
  certs_length _ := rfl
  concl i := negs i.u = 0
  sound i h := by
    obtain ⟨h0, h1, h2⟩ := certified3.1 h
    exact window_definite i.w i.u h0 h1 h2

/-- **Soundness of the window.** -/
@[gaimua_req "GM-MCL-001"]
theorem sound (i : Inst) (h : skeleton.Certified i) : negs i.u = 0 := skeleton.apply i h

/-- **Every role of the window is necessary.** -/
@[gaimua_req "GM-MCL-007"]
theorem all_necessary : AllNecessary skeleton := by
  intro r
  match r with
  | ⟨0, _⟩ =>
    refine ⟨⟨[-1, -1, -1], [-1]⟩, fun r' hr => ?_, show ¬ negs [-1] = 0 by decide⟩
    match r' with
    | ⟨0, _⟩ => exact absurd rfl hr
    | ⟨1, _⟩ => exact show c1 _ by simp [c1]
    | ⟨2, _⟩ => exact show c2 _ by unfold c2; decide
  | ⟨1, _⟩ =>
    refine ⟨⟨[], [-1, -1, -1, -1]⟩, fun r' hr => ?_, show ¬ negs [-1, -1, -1, -1] = 0 by decide⟩
    match r' with
    | ⟨0, _⟩ => exact show c0 _ by simp [c0]
    | ⟨1, _⟩ => exact absurd rfl hr
    | ⟨2, _⟩ => exact show c2 _ by unfold c2; decide
  | ⟨2, _⟩ =>
    refine ⟨⟨[], [-1]⟩, fun r' hr => ?_, show ¬ negs [-1] = 0 by decide⟩
    match r' with
    | ⟨0, _⟩ => exact show c0 _ by simp [c0]
    | ⟨1, _⟩ => exact show c1 _ by simp [c1]
    | ⟨2, _⟩ => exact absurd rfl hr

/-- **Nonempty instance (G-NONVACUOUS):** `w = ⟨1⟩`, `u = ⟨2, 3, 5⟩`. -/
theorem nonvacuous : skeleton.Certified ⟨[1], [2, 3, 5]⟩ :=
  certified3.2 ⟨show c0 _ by simp [c0], show c1 _ by simp [c1], show c2 _ by unfold c2; decide⟩

end Window

end GaiMua.Method
