import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The geometric summit reduced to a surface section (M5, P2.6; T3-ATTACK-PLAN version 2.1, §1A.4)

Let `X` be a fourfold, `S ⊂ X` a smooth complete-intersection surface section, `A = j* : H²(X) → H²(S)` (injective, weak
Lefschetz) and `G = j_* : H²(S) → H⁶(X)` its Poincaré transpose, so that `G ∘ A = L² : H²(X) → H⁶(X)`, invertible
(hard Lefschetz). B in degree 2 for `X` asks that `L⁻²` be algebraic. With `π = A ∘ L⁻² ∘ G` (the projector of `H²(S)`
onto the restricted classes along the vanishing classes):

* `inverse_factor` — for any left inverse `r` of `A` and any right inverse `σ` of `G`: **`L⁻² = r ∘ π ∘ σ`**;
* `pi_of_projector` — for any left inverse `r` of `A`, `P = A ∘ r` is a projector onto the same image, and if
  `M = P + P† − 1` is invertible (`P†` the adjoint for the intersection form on `S`, `π† = π`), then **`π = P ∘ M⁻¹`**.

Since algebraic correspondences are closed under composition, transposition and the inverse of an invertible
algebraic endomorphism (`GaiMua.Base.Motivic.inv_mem`), the two identities give: **B in degree 2 for `X` holds as soon
as `j*` has an algebraic left inverse `r` with `M` invertible** (then `σ = rᵗ`, `P†`, `M⁻¹`, `π` and `L⁻²` are
algebraic); conversely B gives `r = L⁻² ∘ G`. The summit G2 is thereby equivalent to the algebraicity of one map on
`S × X`. The identities were first checked by the engine on 29 random finite shadows with indefinite forms (29/29).
-/

namespace GaiMua.Research.StandardConjectures.Section

variable {K VX US WX : Type*} [Field K] [AddCommGroup VX] [Module K VX] [AddCommGroup US] [Module K US]
  [AddCommGroup WX] [Module K WX]

/-- **`L⁻² = r ∘ π ∘ σ`.** -/
theorem inverse_factor (A : VX →ₗ[K] US) (G : US →ₗ[K] WX) (einv : WX →ₗ[K] VX)
    (he₁ : einv ∘ₗ (G ∘ₗ A) = LinearMap.id) (he₂ : (G ∘ₗ A) ∘ₗ einv = LinearMap.id)
    (r : US →ₗ[K] VX) (hr : r ∘ₗ A = LinearMap.id) (σ : WX →ₗ[K] US) (hσ : G ∘ₗ σ = LinearMap.id) :
    r ∘ₗ (A ∘ₗ einv ∘ₗ G) ∘ₗ σ = einv := by
  have : r ∘ₗ (A ∘ₗ einv ∘ₗ G) ∘ₗ σ = (r ∘ₗ A) ∘ₗ einv ∘ₗ (G ∘ₗ σ) := by
    simp only [LinearMap.comp_assoc]
  rw [this, hr, hσ, LinearMap.id_comp, LinearMap.comp_id]

/-- **`π = P ∘ M⁻¹`.** Here `Pd` is the adjoint of `P` and `π` is self-adjoint; only the two consequences used are
assumed: `π ∘ Pd = π` (the adjoint of `P ∘ π = π`) and the projector identities. -/
theorem pi_of_projector (π P Pd Minv : Module.End K US) (hπP : π * P = P) (hπPd : π * Pd = π)
    (hπ2 : π * π = π) (hMinv : (P + Pd - 1) * Minv = 1) : π = P * Minv := by
  have hπM : π * (P + Pd - 1) = P := by
    rw [mul_sub, mul_add, hπP, hπPd, mul_one]; abel
  calc π = π * ((P + Pd - 1) * Minv) := by rw [hMinv, mul_one]
    _ = (π * (P + Pd - 1)) * Minv := by rw [mul_assoc]
    _ = P * Minv := by rw [hπM]

/-- **Nonempty instance (G-NONVACUOUS):** `VX = WX = US = K`, `A = G = r = σ = id`, `L² = id`. -/
theorem section_nonvacuous :
    (LinearMap.id : K →ₗ[K] K) ∘ₗ ((LinearMap.id : K →ₗ[K] K) ∘ₗ LinearMap.id ∘ₗ LinearMap.id) ∘ₗ LinearMap.id =
      LinearMap.id :=
  inverse_factor LinearMap.id LinearMap.id LinearMap.id (by rfl) (by rfl) LinearMap.id (by rfl) LinearMap.id (by rfl)

end GaiMua.Research.StandardConjectures.Section
