import GaiMua.Research.StandardConjectures.ScalarBridge

/-!
# The scalar criterion for B in degree 2 (M5, P4.6; the geometric summit G2)

For a fourfold `X` in a family, `H²(X) = NS ⊕ T` (divisors and the transcendental part, orthogonal for `∫ a b L²`) and
`L² : H² → H⁶` is an isomorphism (hard Lefschetz). Let `D : H⁶ → H²` be the action of one algebraic cycle of codimension
2 on `X × X` (for a fibration `f : X → S` over a surface, `X ×_S X`, acting by `f^* f_*`). If the monodromy of the
family acts on `T` irreducibly with commutant the scalars and trivially on `NS`, the monodromy-equivariant `D ∘ L²`
preserves the decomposition and is a scalar `μ` on `T` (Schur). The cycles `D_i × D_j` (products of divisors) act
`H⁶ → H²` by `x ↦ (∫ D_i x) D_j`; they kill `L² T` and realize every endomorphism of `NS` on `L² NS`.

* `scalar_B2` — **if `μ ≠ 0`, B holds in degree 2**: `u = μ⁻¹ D + e` with `e` a combination of divisor products is
  algebraic and `u ∘ L² = 1` on `H²`. No inverse correspondence and no auxiliary surface are needed; the content is one
  algebraic correspondence that is nonzero on `L² T`, and big monodromy.
-/

namespace GaiMua.Research.StandardConjectures.ScalarB

variable {K : Type*} [Field K] {N T H6 : Type*} [AddCommGroup N] [Module K N] [AddCommGroup T] [Module K T]
  [AddCommGroup H6] [Module K H6]

/-- **The scalar criterion for B in degree 2.** -/
theorem scalar_B2 (L2 : (N × T) →ₗ[K] H6) (Alg : Submodule K (H6 →ₗ[K] (N × T))) (D : H6 →ₗ[K] (N × T))
    (hD : D ∈ Alg) (A : N →ₗ[K] N) (μ : K) (hμ : μ ≠ 0) (hDL : ∀ n t, D (L2 (n, t)) = (A n, μ • t))
    (hcorr : ∀ M : N →ₗ[K] N, ∃ e ∈ Alg, ∀ n t, e (L2 (n, t)) = (M n, 0)) :
    ∃ u ∈ Alg, ∀ v, u (L2 v) = v := by
  obtain ⟨e, he, hee⟩ := hcorr (LinearMap.id - μ⁻¹ • A)
  refine ⟨μ⁻¹ • D + e, Alg.add_mem (Alg.smul_mem _ hD) he, ?_⟩
  rintro ⟨n, t⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hDL, hee, LinearMap.sub_apply, LinearMap.id_apply]
  ext
  · simp only [Prod.smul_mk, Prod.fst_add]
    rw [show μ⁻¹ • A n + (n - μ⁻¹ • A n) = n by abel]
  · simp only [Prod.smul_mk, Prod.snd_add, add_zero, smul_smul, inv_mul_cancel₀ hμ, one_smul]

/-- **Nonempty instance (G-NONVACUOUS)**: `N = T = ℚ`, `H⁶ = ℚ²`, `L² = id`, `D = 2 · id`, `μ = 2`, `Alg` everything. -/
theorem scalarB_nonvacuous : ∃ u ∈ (⊤ : Submodule ℚ ((ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ))),
    ∀ v, u ((LinearMap.id : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) v) = v :=
  scalar_B2 (K := ℚ) (N := ℚ) (T := ℚ) (H6 := ℚ × ℚ) LinearMap.id ⊤ ((2 : ℚ) • LinearMap.id) Submodule.mem_top
    ((2 : ℚ) • LinearMap.id) 2 two_ne_zero (fun n t => by simp)
    (fun M => ⟨(M.comp (LinearMap.fst ℚ ℚ ℚ)).prod 0, Submodule.mem_top, fun n t => by simp⟩)

end GaiMua.Research.StandardConjectures.ScalarB
