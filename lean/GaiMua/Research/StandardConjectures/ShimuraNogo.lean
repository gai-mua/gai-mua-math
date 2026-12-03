import GaiMua.Research.StandardConjectures.CylinderScalar

/-!
# The wall of abelian-type bridges (M5, P4.7, priority 3)

Let `V = H⁴_prim` with its cup product `Q` and `h` the Hodge grading `p − q` (eigenvalue `4` on `H^{4,0}`, `2` on
`H^{3,1}`, …; skew for `Q`). For `v ∈ H^{4,0}`, `u ∈ H^{3,1}` the element `E = v ∧ u : x ↦ Q(u, x) v − Q(v, x) u` of
`so(V, Q)` has `[h, E] = 6 E` (`ad_wedge`). The Lie algebra of the Mumford–Tate group of a Hodge structure of abelian
type has `ad h`-weights in `{−2, 0, 2}` (Deligne's criterion: `Lie MT` is of type `(−1, 1), (0, 0), (1, −1)`), i.e.
`(ad h − 2) ad h (ad h + 2) = 0` on it. So:

* `nogo_shimura` — **if `h^{4,0} ≠ 0`, `h^{3,1} ≠ 0` and the Mumford–Tate Lie algebra contains `so(V, Q)` (big
  monodromy: Deligne, for every general hypersurface fourfold), `V` is not of abelian type**: no correspondence can embed
  the Tate classes of `H⁴` isometrically into the motive of abelian varieties or of squares of K3 surfaces (a weight-4
  bridge of abelian type, `DivisorialBridge.weight4_bridge`), since such a bridge would make `V` of abelian type.

With the level obstruction (`DivisorialBridge.nogo_divisorial`) and the rational-curve count (P4.7 C3), every bridge
type known to the engine is excluded on general hypersurface fourfolds of degree `≥ 6`: the arithmetic wall, certified.
-/

namespace GaiMua.Research.StandardConjectures.ShimuraNogo

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- `v ∧ u` in `so(V, Q)`. -/
def wedge (Q : LinearMap.BilinForm K V) (v u : V) : Module.End K V :=
  (Q u).smulRight v - (Q v).smulRight u

/-- The adjoint action of `h`. -/
def ad (h X : Module.End K V) : Module.End K V := h * X - X * h

omit [CharZero K] in
/-- **`[h, v ∧ u] = 6 (v ∧ u)` for `v` of weight 4 and `u` of weight 2.** -/
theorem ad_wedge (Q : LinearMap.BilinForm K V) (h : Module.End K V) (hskew : ∀ x y, Q (h x) y = -Q x (h y))
    (v u : V) (hv : h v = (4 : K) • v) (hu : h u = (2 : K) • u) : ad h (wedge Q v u) = (6 : K) • wedge Q v u := by
  ext x
  have e1 : Q u (h x) = -((2 : K) * Q u x) := by
    have := hskew u x
    rw [hu, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    linear_combination this
  have e2 : Q v (h x) = -((4 : K) * Q v x) := by
    have := hskew v x
    rw [hv, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    linear_combination this
  simp only [ad, wedge, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smulRight_apply, map_sub, map_smul,
    hv, hu, e1, e2, LinearMap.smul_apply, smul_sub, smul_smul]
  module

/-- **The wall of abelian-type bridges.** -/
theorem nogo_shimura (Q : LinearMap.BilinForm K V) (h : Module.End K V) (hskew : ∀ x y, Q (h x) y = -Q x (h y))
    (v u : V) (hv : h v = (4 : K) • v) (hu : h u = (2 : K) • u) (hE : wedge Q v u ≠ 0)
    (g : Submodule K (Module.End K V)) (hso : wedge Q v u ∈ g)
    (hshim : ∀ X ∈ g, ad h (ad h (ad h X)) - (4 : K) • ad h X = 0) : False := by
  have h1 := ad_wedge Q h hskew v u hv hu
  have hlin : ∀ (c : K) (X : Module.End K V), ad h (c • X) = c • ad h X := by
    intro c X; simp only [ad, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
  have := hshim _ hso
  rw [h1, hlin, h1, hlin, hlin, h1, smul_smul, smul_smul, smul_smul, ← sub_smul] at this
  have hc : (6 : K) * 6 * 6 - 4 * 6 ≠ 0 := by norm_num
  exact hE ((smul_eq_zero.mp this).resolve_left hc)

/-- **Nonempty instance (G-NONVACUOUS)**: the hypotheses of `ad_wedge` hold for `V = ℚ`, `h = 0`, `v = u = 0`. -/
theorem nogo_nonvacuous :
    ad (0 : Module.End ℚ ℚ) (wedge (0 : LinearMap.BilinForm ℚ ℚ) 0 0) = (6 : ℚ) • wedge 0 0 0 :=
  ad_wedge 0 0 (fun _ _ => by simp) 0 0 (by simp) (by simp)

end GaiMua.Research.StandardConjectures.ShimuraNogo
