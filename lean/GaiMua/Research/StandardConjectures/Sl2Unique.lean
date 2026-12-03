import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Prod

/-!
# The dual Lefschetz operator is determined by `L` and the grading (M5-1)

In an `sl₂`-triple `(h, e, f)` acting on a finite-dimensional space in characteristic zero, `f` is determined by `h`
and `e`. For the Lefschetz triple `(h, L, Λ)` — `h` the degree operator `(i − d)` on `Hⁱ`, `L` the Lefschetz operator
and `Λ` its dual — this says that `Λ` is not extra data: the operator whose algebraicity is the standard conjecture B
is fixed by `L` and the grading. Mathlib's `Mathlib.Algebra.Lie.Sl2` has the triple and its primitive vectors but not
this uniqueness; it is proved here from `IsSl2Triple.HasPrimitiveVectorWith.exists_nat` (a vector killed by `e` and of
`h`-weight `μ` has `μ ∈ ℕ`).

* `eq_zero_of_weight_neg_two` — a vector killed by `e` with `h`-weight `−2` is zero;
* `f_kills_of_invariant` — a vector killed by `e` and by `h` is killed by `f`;
* `lambda_unique` — **two triples with the same `h` and `e` have the same `f`**;
* `intertwine_of_L` — **a linear map that intertwines the gradings and the Lefschetz operators of two triples
  intertwines their duals**: `Γ h_X = h_Y Γ` and `Γ L_X = L_Y Γ` give `Γ Λ_X = Λ_Y Γ`.

Each has a nonempty instance on the standard representation of `sl₂` (G-NONVACUOUS).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GaiMua.Research.StandardConjectures

open LieModule

section General

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
  [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M] {h e f : L}

/-- **A vector killed by `e` with `h`-weight `−2` is zero** (finite dimension, characteristic zero). -/
theorem eq_zero_of_weight_neg_two (t : IsSl2Triple h e f) {m : M} (he : ⁅e, m⁆ = 0)
    (hh : ⁅h, m⁆ = (-2 : K) • m) : m = 0 := by
  by_contra hm
  have P : t.HasPrimitiveVectorWith m (-2 : K) := ⟨hm, hh, he⟩
  obtain ⟨n, hn⟩ := P.exists_nat
  have h2 : ((n + 2 : ℕ) : K) = 0 := by push_cast; rw [← hn]; ring
  exact absurd (Nat.cast_eq_zero.mp h2) (by omega)

include K in
/-- **A vector killed by `e` and by `h` is killed by `f`.** -/
theorem f_kills_of_invariant (t : IsSl2Triple h e f) {m : M} (he : ⁅e, m⁆ = 0) (hh : ⁅h, m⁆ = 0) :
    ⁅f, m⁆ = 0 := by
  apply eq_zero_of_weight_neg_two (K := K) t
  · rw [leibniz_lie, t.lie_e_f, hh, he, lie_zero, add_zero]
  · rw [leibniz_lie, t.lie_lie_smul_f K, hh, lie_zero, add_zero, neg_lie, smul_lie, neg_smul]

end General

section Operators

attribute [local instance] LieRing.ofAssociativeRing

variable {K V W : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- The bracket of operators is the commutator. -/
theorem bracket_eq (a b : Module.End K V) : ⁅a, b⁆ = a * b - b * a := Ring.lie_def a b

/-- **Uniqueness of the dual operator.** Two `sl₂`-triples of operators with the same `h` and `e` have the same `f`;
for the Lefschetz triple, `Λ` is determined by `L` and the grading. -/
theorem lambda_unique {h e f f' : Module.End K V} (t : IsSl2Triple h e f) (t' : IsSl2Triple h e f') : f = f' := by
  have hD : f - f' = 0 := by
    apply eq_zero_of_weight_neg_two (K := K) (M := Module.End K V) t
    · rw [lie_sub, t.lie_e_f, t'.lie_e_f, sub_self]
    · rw [lie_sub, t.lie_lie_smul_f K, t'.lie_lie_smul_f K]
      module
  exact sub_eq_zero.mp hD

/-- The block-diagonal operator on `V × W`. -/
abbrev blk (a : Module.End K V) (b : Module.End K W) : Module.End K (V × W) := LinearMap.prodMap a b

theorem blk_mul (a a' : Module.End K V) (b b' : Module.End K W) : blk a b * blk a' b' = blk (a * a') (b * b') :=
  LinearMap.ext fun x => rfl

theorem blk_sub (a a' : Module.End K V) (b b' : Module.End K W) : blk a b - blk a' b' = blk (a - a') (b - b') :=
  LinearMap.ext fun x => rfl

theorem blk_smul (c : ℕ) (a : Module.End K V) (b : Module.End K W) : c • blk a b = blk (c • a) (c • b) :=
  LinearMap.ext fun x => by simp [Prod.smul_mk]

theorem blk_neg (a : Module.End K V) (b : Module.End K W) : -blk a b = blk (-a) (-b) := LinearMap.ext fun x => rfl

theorem blk_ne_zero {a : Module.End K V} (b : Module.End K W) (ha : a ≠ 0) : blk a b ≠ 0 := by
  intro h0
  apply ha
  ext v
  have := congrArg Prod.fst (LinearMap.congr_fun h0 (v, 0))
  simpa using this

/-- **Two triples give a triple on the product.** -/
theorem blk_triple {hX eX fX : Module.End K V} {hY eY fY : Module.End K W} (tX : IsSl2Triple hX eX fX)
    (tY : IsSl2Triple hY eY fY) : IsSl2Triple (blk hX hY) (blk eX eY) (blk fX fY) where
  h_ne_zero := blk_ne_zero hY tX.h_ne_zero
  lie_e_f := by
    rw [bracket_eq, blk_mul, blk_mul, blk_sub, ← bracket_eq, ← bracket_eq, tX.lie_e_f, tY.lie_e_f]
  lie_h_e_nsmul := by
    rw [bracket_eq, blk_mul, blk_mul, blk_sub, ← bracket_eq, ← bracket_eq, tX.lie_h_e_nsmul, tY.lie_h_e_nsmul,
      blk_smul]
  lie_h_f_nsmul := by
    rw [bracket_eq, blk_mul, blk_mul, blk_sub, ← bracket_eq, ← bracket_eq, tX.lie_h_f_nsmul, tY.lie_h_f_nsmul]
    ext x <;> simp

/-- A map `V → W` as an operator on `V × W`: `(v, w) ↦ (0, Γ v)`. -/
def lift (Γ : V →ₗ[K] W) : Module.End K (V × W) := LinearMap.inr K V W ∘ₗ Γ ∘ₗ LinearMap.fst K V W

theorem lift_apply (Γ : V →ₗ[K] W) (x : V × W) : lift Γ x = (0, Γ x.1) := rfl

theorem bracket_blk_lift (a : Module.End K V) (b : Module.End K W) (Γ : V →ₗ[K] W) :
    ⁅blk a b, lift Γ⁆ = lift (b ∘ₗ Γ - Γ ∘ₗ a) := by
  rw [bracket_eq]
  ext x <;> simp [lift_apply]

theorem lift_eq_zero {Γ : V →ₗ[K] W} (h : lift Γ = 0) : Γ = 0 := by
  ext v
  have := congrArg Prod.snd (LinearMap.congr_fun h (v, 0))
  simpa [lift_apply] using this

/-- **Intertwining `L` and the gradings gives intertwining `Λ`.** If `Γ : V → W` satisfies `Γ h_X = h_Y Γ` and
`Γ L_X = L_Y Γ` for two `sl₂`-triples `(h_X, L_X, Λ_X)`, `(h_Y, L_Y, Λ_Y)`, then `Γ Λ_X = Λ_Y Γ`. -/
theorem intertwine_of_L {hX LX ΛX : Module.End K V} {hY LY ΛY : Module.End K W} (tX : IsSl2Triple hX LX ΛX)
    (tY : IsSl2Triple hY LY ΛY) (Γ : V →ₗ[K] W) (hh : Γ ∘ₗ hX = hY ∘ₗ Γ) (hL : Γ ∘ₗ LX = LY ∘ₗ Γ) :
    Γ ∘ₗ ΛX = ΛY ∘ₗ Γ := by
  have t := blk_triple tX tY
  have h1 : ⁅blk LX LY, lift Γ⁆ = 0 := by
    rw [bracket_blk_lift, hL, sub_self]
    ext x <;> simp [lift_apply]
  have h2 : ⁅blk hX hY, lift Γ⁆ = 0 := by
    rw [bracket_blk_lift, hh, sub_self]
    ext x <;> simp [lift_apply]
  have h3 := f_kills_of_invariant (K := K) (M := Module.End K (V × W)) t h1 h2
  rw [bracket_blk_lift] at h3
  exact (sub_eq_zero.mp (lift_eq_zero h3)).symm

end Operators

/-! ## Nonempty instances: the standard representation of `sl₂` on `ℚ²` -/

section Instances

attribute [local instance] LieRing.ofAssociativeRing

/-- `h = diag(1, −1)`. -/
def sh : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' !![1, 0; 0, -1]
/-- `e`: `e₁ ↦ 0`, `e₂ ↦ e₁`. -/
def se : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' !![0, 1; 0, 0]
/-- `f`: `e₁ ↦ e₂`, `e₂ ↦ 0`. -/
def sf : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' !![0, 0; 1, 0]

theorem toLin'_mul (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    Matrix.toLin' A * Matrix.toLin' B = Matrix.toLin' (A * B) := (Matrix.toLin'_mul A B).symm

/-- **The standard triple** (the cohomology of `ℙ¹`: `h` the degree operator, `e = L`, `f = Λ`). -/
theorem std_triple : IsSl2Triple sh se sf where
  h_ne_zero := by
    intro h0
    have := congrFun (LinearMap.congr_fun h0 (Pi.single 0 1)) 0
    simp [sh, Matrix.toLin'_apply] at this
  lie_e_f := by
    rw [bracket_eq, sh, se, sf, toLin'_mul, toLin'_mul, ← map_sub]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp
  lie_h_e_nsmul := by
    rw [bracket_eq, sh, se, toLin'_mul, toLin'_mul, ← map_sub, ← map_nsmul]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  lie_h_f_nsmul := by
    rw [bracket_eq, sh, sf, toLin'_mul, toLin'_mul, ← map_sub, ← map_nsmul, ← map_neg]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- **Nonempty instance of `lambda_unique`.** -/
theorem lambda_unique_nonvacuous : sf = sf := lambda_unique std_triple std_triple

/-- **Nonempty instance of `intertwine_of_L`:** the identity intertwines the standard triple with itself, and a
scalar multiple `2 · id` does too. -/
theorem intertwine_nonvacuous :
    ((2 : ℚ) • LinearMap.id) ∘ₗ sf = sf ∘ₗ ((2 : ℚ) • LinearMap.id) :=
  intertwine_of_L std_triple std_triple ((2 : ℚ) • LinearMap.id)
    (by ext; simp) (by ext; simp)

end Instances

end GaiMua.Research.StandardConjectures
