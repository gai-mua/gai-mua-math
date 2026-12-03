import GaiMua.Research.StandardConjectures.FermatRankTwo

/-!
# B in degree 2 for complete intersections in varieties with B (M5, P4.10; the geometric summit G2)

Let `X ⊂ Y` be a smooth complete intersection of `c` ample divisors, `dim X = 4`. By the Lefschetz hyperplane theorem the
restriction `r : H²(Y) → H²(X)` is an isomorphism (`dim X ≥ 3`), and the Gysin map `g = i_* : H⁶(X) → H^{6+2c}(Y)` sends
`L_X²(r y)` to `L_Y^{2+c} y` (projection formula, `[X] = L^c`). If `Y` satisfies B (an algebraic `Λ` with
`Λ ∘ L_Y^{2+c} = 1` on `H²(Y)`), then `u = r ∘ Λ ∘ g` is algebraic (`r`, `g` are the graph of `i`) and `u ∘ L_X² = 1`:

* `B2_of_section` — **B in degree 2 for `X`.** With Lieberman (abelian varieties), Kleiman (products of curves and
  surfaces) and Charles–Markman (`K3^[n]` type): every smooth fourfold that is a complete intersection of ample divisors
  in such a variety — e.g. hypersurfaces in abelian fivefolds, with `h^{2,0} = 10` — satisfies G2.
-/

namespace GaiMua.Research.StandardConjectures.SectionB

open GaiMua.Research.StandardConjectures.Atlas

variable {K : Type*} [Field K]

/-- **B in degree 2 for a complete-intersection fourfold in a variety with B.** -/
theorem B2_of_section (M : AlgMaps K) {H2X H2Y H6X HtY : Type} [AddCommGroup H2X] [Module K H2X] [AddCommGroup H2Y]
    [Module K H2Y] [AddCommGroup H6X] [Module K H6X] [AddCommGroup HtY] [Module K HtY]
    (r : H2Y →ₗ[K] H2X) (hr : Function.Surjective r) (g : H6X →ₗ[K] HtY) (LX : H2X →ₗ[K] H6X)
    (LY : H2Y →ₗ[K] HtY) (hgL : g ∘ₗ LX ∘ₗ r = LY) (Λ : HtY →ₗ[K] H2Y) (hΛ : Λ ∘ₗ LY = LinearMap.id)
    (ar : M.alg r) (ag : M.alg g) (aΛ : M.alg Λ) :
    ∃ u : H6X →ₗ[K] H2X, M.alg u ∧ u ∘ₗ LX = LinearMap.id := by
  refine ⟨r ∘ₗ Λ ∘ₗ g, M.comp r (Λ ∘ₗ g) ar (M.comp Λ g aΛ ag), ?_⟩
  ext x
  obtain ⟨y, rfl⟩ := hr x
  have h1 : g (LX (r y)) = LY y := by
    have := congrArg (fun f => f y) hgL
    simpa using this
  have h2 : Λ (LY y) = y := by
    have := congrArg (fun f => f y) hΛ
    simpa using this
  simp only [LinearMap.comp_apply, LinearMap.id_apply, h1, h2]

/-- **Nonempty instance (G-NONVACUOUS)**: all spaces `ℚ`, every map the identity, every map algebraic. -/
theorem sectionB_nonvacuous :
    ∃ u : ℚ →ₗ[ℚ] ℚ, True ∧ u ∘ₗ (LinearMap.id : ℚ →ₗ[ℚ] ℚ) = LinearMap.id := by
  obtain ⟨u, -, hu⟩ := B2_of_section (K := ℚ) ⟨fun _ => True, fun _ _ _ _ => trivial⟩
    (H2X := ℚ) (H2Y := ℚ) (H6X := ℚ) (HtY := ℚ) LinearMap.id (fun x => ⟨x, rfl⟩) LinearMap.id LinearMap.id
    LinearMap.id rfl LinearMap.id rfl trivial trivial trivial
  exact ⟨u, trivial, hu⟩

end GaiMua.Research.StandardConjectures.SectionB
