import GaiMua.Research.StandardConjectures.Sl2Unique
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Structural rules: B on a product from B on the factors (M5-K, K4; D54)

The kernel at high dimension does not expand the cohomology of a product; it uses a rule. On `H(X × Y) = H(X) ⊗ H(Y)`
the degree operator and the Lefschetz operator are `h_X ⊗ 1 + 1 ⊗ h_Y` and `L_X ⊗ 1 + 1 ⊗ L_Y`.

* `tsum_bracket` — `⁅a ⊗ 1 + 1 ⊗ b, c ⊗ 1 + 1 ⊗ d⁆ = ⁅a, c⁆ ⊗ 1 + 1 ⊗ ⁅b, d⁆`;
* `tsum_triple` — two `sl₂`-triples give the diagonal triple on the tensor product;
* `lambda_product` — **the dual operator of the product is `Λ_X ⊗ 1 + 1 ⊗ Λ_Y`** (any operator completing the product
  grading and Lefschetz operator to a triple is this one: `lambda_unique`);
* `product_B` — **B for `X` and for `Y` gives B for `X × Y`**, when the algebraic operators of the product contain the
  exterior products `u ⊗ 1`, `1 ⊗ v` of algebraic operators of the factors (Kleiman's product stability).
-/

namespace GaiMua.Research.StandardConjectures

open TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

variable {K V W : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- `a ⊗ 1 + 1 ⊗ b`. -/
noncomputable def tsum (a : Module.End K V) (b : Module.End K W) : Module.End K (V ⊗[K] W) :=
  a.rTensor W + b.lTensor V

theorem rl_comm (a : Module.End K V) (d : Module.End K W) : a.rTensor W * d.lTensor V = d.lTensor V * a.rTensor W := by
  change a.rTensor W ∘ₗ d.lTensor V = d.lTensor V ∘ₗ a.rTensor W
  rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

theorem tsum_bracket (a c : Module.End K V) (b d : Module.End K W) :
    ⁅tsum a b, tsum c d⁆ = tsum ⁅a, c⁆ ⁅b, d⁆ := by
  simp only [Ring.lie_def, tsum, add_mul, mul_add, LinearMap.rTensor_sub, LinearMap.lTensor_sub,
    ← LinearMap.rTensor_mul, ← LinearMap.lTensor_mul, rl_comm a d, rl_comm c b]
  abel

theorem tsum_nsmul (k : ℕ) (a : Module.End K V) (b : Module.End K W) : k • tsum a b = tsum (k • a) (k • b) := by
  simp only [tsum, smul_add]
  congr 1
  · ext x; simp [LinearMap.rTensor_tmul, TensorProduct.smul_tmul']
  · ext x; simp [LinearMap.lTensor_tmul]

theorem tsum_neg (a : Module.End K V) (b : Module.End K W) : -tsum a b = tsum (-a) (-b) := by
  simp [tsum, LinearMap.rTensor_neg, LinearMap.lTensor_neg, neg_add]
  abel

/-- **The diagonal triple on the tensor product.** -/
theorem tsum_triple {hX eX fX : Module.End K V} {hY eY fY : Module.End K W} (tX : IsSl2Triple hX eX fX)
    (tY : IsSl2Triple hY eY fY) (hne : tsum hX hY ≠ 0) : IsSl2Triple (tsum hX hY) (tsum eX eY) (tsum fX fY) where
  h_ne_zero := hne
  lie_e_f := by rw [tsum_bracket, tX.lie_e_f, tY.lie_e_f]
  lie_h_e_nsmul := by rw [tsum_bracket, tX.lie_h_e_nsmul, tY.lie_h_e_nsmul, tsum_nsmul]
  lie_h_f_nsmul := by rw [tsum_bracket, tX.lie_h_f_nsmul, tY.lie_h_f_nsmul, tsum_nsmul, tsum_neg]

/-- **The dual operator of a product.** -/
theorem lambda_product {hX LX ΛX : Module.End K V} {hY LY ΛY : Module.End K W} (tX : IsSl2Triple hX LX ΛX)
    (tY : IsSl2Triple hY LY ΛY) (hne : tsum hX hY ≠ 0) {Λ : Module.End K (V ⊗[K] W)}
    (t : IsSl2Triple (tsum hX hY) (tsum LX LY) Λ) : Λ = tsum ΛX ΛY :=
  lambda_unique t (tsum_triple tX tY hne)

/-- **B for the factors gives B for the product.** -/
theorem product_B {hX LX ΛX : Module.End K V} {hY LY ΛY : Module.End K W} (tX : IsSl2Triple hX LX ΛX)
    (tY : IsSl2Triple hY LY ΛY) (hne : tsum hX hY ≠ 0) {Λ : Module.End K (V ⊗[K] W)}
    (t : IsSl2Triple (tsum hX hY) (tsum LX LY) Λ) (AX : Subalgebra K (Module.End K V))
    (AY : Subalgebra K (Module.End K W)) (A : Subalgebra K (Module.End K (V ⊗[K] W)))
    (hX : ∀ u ∈ AX, u.rTensor W ∈ A) (hY : ∀ v ∈ AY, v.lTensor V ∈ A) (hBX : ΛX ∈ AX) (hBY : ΛY ∈ AY) : Λ ∈ A := by
  rw [lambda_product tX tY hne t]
  exact A.add_mem (hX _ hBX) (hY _ hBY)

end GaiMua.Research.StandardConjectures
