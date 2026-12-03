import GaiMua.Research.StandardConjectures.DivisorialBridge

/-!
# The scalar bridge: lines on quartic fourfolds (M5, P4.5)

For a smooth hypersurface fourfold `Y ⊂ ℙ⁵` with Fano scheme of lines `F` and cylinder correspondence `α` (lines
meeting a cycle), the composite `α^t ∘ (g ·) ∘ α` acts on the primitive cohomology `H⁴_prim(Y)` and commutes with the
monodromy of the universal family. By Deligne (Weil II, the monodromy of the vanishing cohomology of an
even-dimensional hypersurface is Zariski dense in the orthogonal group) its commutant is the scalars, so
`∫_F (αx)(αy) g = λ ⟨x, y⟩` for one rational `λ`, an identity of algebraic correspondences on `Y × Y` valid for every
member of the family, hence (specialization of cycles) in characteristic `p`. On one complex member, Hodge–Riemann on
`F` (`∫ D² g < 0` on real primitive `(1,1)` classes) and `⟨x, x⟩ > 0` on real primitive `(2,2)` classes, with `α ≠ 0`
on vanishing cohomology (Shimada, `d ≤ n − 1`), give `λ < 0` (`scalar_sign`).

* `scalar_sign` — `λ < 0` from one witness with `⟨x₀, x₀⟩ > 0` and `∫ (αx₀)² g < 0`;
* `scalar_bridge` — with `λ < 0`, nondegeneracy of `⟨ , ⟩` on primitive numerical classes and the Hodge index theorem on
  `F`, **the Hodge-type form is positive on every nonzero primitive algebraic class of `Y`** (injectivity of `α` is
  derived, not assumed).
-/

namespace GaiMua.Research.StandardConjectures.ScalarBridge

variable {V W : Type*}

/-- **The sign of the scalar.** -/
theorem scalar_sign (Q : V → V → ℝ) (I : W → W → ℝ) (α : V → W) (lam : ℝ) (x₀ : V)
    (hrel : I (α x₀) (α x₀) = lam * Q x₀ x₀) (hQ : 0 < Q x₀ x₀) (hI : I (α x₀) (α x₀) < 0) : lam < 0 := by
  rw [hrel] at hI
  by_contra h
  push Not at h
  have := mul_nonneg h hQ.le
  linarith

/-- **The scalar bridge.** -/
theorem scalar_bridge [Zero V] [Zero W] (Q : V → V → ℝ) (I : W → W → ℝ) (α : V → W) (lam : ℝ) (hlam : lam < 0)
    (S : Set V) (NSprim : Set W) (hrel : ∀ x ∈ S, ∀ y ∈ S, I (α x) (α y) = lam * Q x y)
    (hI0 : ∀ w, I 0 w = 0) (hnd : ∀ x ∈ S, (∀ y ∈ S, Q x y = 0) → x = 0)
    (hmap : ∀ x ∈ S, α x ∈ NSprim) (hindex : ∀ D ∈ NSprim, D ≠ 0 → I D D < 0) :
    ∀ x ∈ S, x ≠ 0 → 0 < Q x x := by
  intro x hx h0
  have hne : α x ≠ 0 := by
    intro hz
    apply h0
    refine hnd x hx fun y hy => ?_
    have := hrel x hx y hy
    rw [hz, hI0] at this
    have hl : lam ≠ 0 := hlam.ne
    exact (mul_eq_zero.mp this.symm).resolve_left hl
  have h1 := hindex (α x) (hmap x hx) hne
  rw [hrel x hx x hx] at h1
  by_contra hn
  push Not at hn
  have : 0 ≤ lam * Q x x := mul_nonneg_of_nonpos_of_nonpos hlam.le hn
  linarith

/-- **Nonempty instance (G-NONVACUOUS)**: `V = W = ℝ`, `α = id`, `I(u, v) = −u v`, `Q(x, y) = x y`, `λ = −1`. -/
theorem scalar_nonvacuous : ∀ x ∈ (Set.univ : Set ℝ), x ≠ 0 → 0 < x * x :=
  scalar_bridge (fun x y => x * y) (fun u v => -(u * v)) id (-1) (by norm_num) Set.univ Set.univ
    (fun x _ y _ => by simp) (fun w => by simp) (fun x _ h => by simpa using h 1 trivial)
    (fun _ _ => trivial) (fun D _ hD => by have := mul_self_pos.mpr hD; linarith)

end GaiMua.Research.StandardConjectures.ScalarBridge
