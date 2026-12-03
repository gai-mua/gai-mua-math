module

public import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# An abstract Weil cohomology as a structure, and Kleiman's implications (M4-9, the M5 base)

The standard conjectures are statements about which operators on cohomology are algebraic. This module fixes the
structure the M5 summits are stated in, without any geometry: a cohomology `H` (a module over a field `K`) with a
subspace `Alg` of algebraic endomorphisms (closed under the algebra operations, containing the identity and the
Lefschetz operator `L`), and a declared dual `Λ`.

* `Weil` — the structure: `Alg` is a subalgebra of `End K H` containing `L`; the conjecture B is `Λ ∈ Alg`;
* `kleiman_polynomial` — Kleiman's reduction: if `Λ` is a polynomial in `L` and the identity, then B holds — the
  algebraic subalgebra contains every polynomial in `L`;
* `kleiman_product` — B from the pieces: when `Λ` is a sum of products of algebraic operators (the form in which the
  dual operator of a product variety is assembled from its factors' operators and the projections), B holds;
* `algebraic_comp`, `algebraic_add` — the closure rules the engine's `Algebraicity` judgments (Chapter 44 worlds,
  `GaiMua.Discover.Algebraicity`) instantiate on finite matrix shadows.

Nothing here asserts that any cohomology theory satisfies B; the summits are conjectures with status O.
-/

@[expose] public section

namespace GaiMua.Base.WeilCohomology

variable (K : Type*) [Field K]

/-- A cohomology with its algebraic endomorphisms, its Lefschetz operator and a declared dual. -/
structure Weil where
  H : Type*
  [grp : AddCommGroup H]
  [mod : Module K H]
  Alg : Subalgebra K (Module.End K H)
  L : Module.End K H
  Λ : Module.End K H
  L_alg : L ∈ Alg

attribute [instance] Weil.grp Weil.mod

variable {K}

/-- The Lefschetz standard conjecture B for `W`: the dual operator is algebraic. -/
def B (W : Weil K) : Prop := W.Λ ∈ W.Alg

/-- **The algebraic operators are closed under composition.** -/
theorem algebraic_comp (W : Weil K) {u v : Module.End K W.H} (hu : u ∈ W.Alg) (hv : v ∈ W.Alg) : u * v ∈ W.Alg :=
  W.Alg.mul_mem hu hv

/-- **…and under sums.** -/
theorem algebraic_add (W : Weil K) {u v : Module.End K W.H} (hu : u ∈ W.Alg) (hv : v ∈ W.Alg) : u + v ∈ W.Alg :=
  W.Alg.add_mem hu hv

/-- **Every polynomial in `L` is algebraic.** -/
theorem poly_L_alg (W : Weil K) (p : Polynomial K) : Polynomial.aeval W.L p ∈ W.Alg :=
  Algebra.adjoin_le (Set.singleton_subset_iff.mpr W.L_alg) (Polynomial.aeval_mem_adjoin_singleton K W.L)

/-- **Kleiman's reduction.** If `Λ` is a polynomial in `L`, then B holds. -/
theorem kleiman_polynomial (W : Weil K) (p : Polynomial K) (hp : W.Λ = Polynomial.aeval W.L p) : B W := by
  unfold B
  rw [hp]
  exact poly_L_alg W p

/-- **B from the pieces.** If `Λ` is a sum of products of algebraic operators — the form in which the dual operator of
a product is assembled from the factors' operators and the projections — then B holds. -/
theorem kleiman_product (W : Weil K) (terms : List (Module.End K W.H × Module.End K W.H))
    (halg : ∀ uv ∈ terms, uv.1 ∈ W.Alg ∧ uv.2 ∈ W.Alg) (hΛ : W.Λ = (terms.map fun uv => uv.1 * uv.2).sum) :
    B W := by
  unfold B
  rw [hΛ]
  clear hΛ
  induction terms with
  | nil => simp [W.Alg.zero_mem]
  | cons uv rest ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨h1, h2⟩ := halg uv (by simp)
    exact W.Alg.add_mem (W.Alg.mul_mem h1 h2) (ih fun x hx => halg x (by simp [hx]))

end GaiMua.Base.WeilCohomology
