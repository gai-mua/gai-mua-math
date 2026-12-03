import GaiMua.Research.StandardConjectures.CubicFourfold

/-!
# Bridges for the arithmetic summit, in general (M5, P4.4)

The cubic fourfold (`CubicFourfold.cubic_hodge`) is one instance of two general mechanisms; both are stated here for
an arbitrary smooth projective fourfold `Y` over an algebraically closed field.

* `divisorial_bridge` — **a divisorial bridge gives the Hodge-type conjecture in codimension 2.** Let `F` be a smooth
  projective variety of dimension `n` with polarization `g`, and `α : H⁴(Y) → H²(F)` the action of an algebraic
  correspondence, sending primitive algebraic classes of `Y` to primitive divisor classes of `F`, injective there, with
  `∫_F (αx)(αy) g^{n−2} = −c ⟨x, y⟩_Y` (`c > 0`) on primitive algebraic classes. The Hodge index theorem for divisors
  on `F` (any characteristic) makes the left side negative, so `⟨x, x⟩_Y > 0`. Every hypothesis is about algebraic
  cycles and intersection numbers.
* `weight4_bridge` — **a weight-4 bridge**: an algebraic correspondence `Γ : H⁴(Y) → H⁴(Z)` sending primitive algebraic
  classes to primitive algebraic classes, injective there, with `⟨Γx, Γy⟩_Z = c ⟨x, y⟩_Y`, transports the conjecture
  from `Z` (an abelian fourfold, Ancona; `S × S`, Ito–Ito–Koshikawa) to `Y`.
* `nogo_divisorial` — the **level obstruction**: if the relation holds on a subspace containing a vector `v` with
  `⟨v, v⟩ > 0` and `α v = 0` (over `ℂ`: the real part of `H^{4,0} ⊕ H^{0,4}`, killed by any morphism of Hodge structures
  to `H²(F)(−1)`), the relation is contradictory. So a divisorial bridge on all of `H⁴_prim` exists only if
  `h^{4,0}(Y) = 0`; for `h^{4,0} > 0` only a weight-4 bridge can carry the Tate classes.
-/

namespace GaiMua.Research.StandardConjectures.DivisorialBridge

variable {V W U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]

omit [Module ℝ V] [Module ℝ W] in
/-- **The divisorial bridge.** -/
theorem divisorial_bridge (Q : V → V → ℝ) (I : W → W → ℝ) (α : V → W) (c : ℝ) (hc : 0 < c) (Prim Alg : Set V)
    (NSprim : Set W) (hrel : ∀ x ∈ Prim, x ∈ Alg → I (α x) (α x) = -c * Q x x)
    (hmap : ∀ x ∈ Prim, x ∈ Alg → α x ∈ NSprim) (hinj : ∀ x ∈ Prim, x ∈ Alg → x ≠ 0 → α x ≠ 0)
    (hindex : ∀ D ∈ NSprim, D ≠ 0 → I D D < 0) :
    ∀ x ∈ Prim, x ∈ Alg → x ≠ 0 → 0 < Q x x := by
  intro x hp ha h0
  have h1 := hindex (α x) (hmap x hp ha) (hinj x hp ha h0)
  rw [hrel x hp ha] at h1
  by_contra hn
  push Not at hn
  have : 0 ≤ -c * Q x x := by nlinarith
  linarith

omit [Module ℝ V] [Module ℝ U] in
/-- **The weight-4 bridge.** -/
theorem weight4_bridge (QY : V → V → ℝ) (QZ : U → U → ℝ) (Γ : V → U) (c : ℝ) (hc : 0 < c)
    (PrimY AlgY : Set V) (PrimZ AlgZ : Set U) (hrel : ∀ x ∈ PrimY, x ∈ AlgY → QZ (Γ x) (Γ x) = c * QY x x)
    (hmap : ∀ x ∈ PrimY, x ∈ AlgY → Γ x ∈ PrimZ ∧ Γ x ∈ AlgZ)
    (hinj : ∀ x ∈ PrimY, x ∈ AlgY → x ≠ 0 → Γ x ≠ 0)
    (hZ : ∀ z ∈ PrimZ, z ∈ AlgZ → z ≠ 0 → 0 < QZ z z) :
    ∀ x ∈ PrimY, x ∈ AlgY → x ≠ 0 → 0 < QY x x := by
  intro x hp ha h0
  have h1 := hZ (Γ x) (hmap x hp ha).1 (hmap x hp ha).2 (hinj x hp ha h0)
  rw [hrel x hp ha] at h1
  by_contra hn
  push Not at hn
  have : c * QY x x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hn
  linarith

omit [AddCommGroup V] [Module ℝ V] [Module ℝ W] in
/-- **The level obstruction.** -/
theorem nogo_divisorial (Q : V → V → ℝ) (I : W → W → ℝ) (α : V → W) (c : ℝ) (hc : 0 < c) (Sub : Set V)
    (hI0 : I 0 0 = 0) (v : V) (hv : v ∈ Sub) (hpos : 0 < Q v v) (hker : α v = 0) :
    ¬ (∀ x ∈ Sub, I (α x) (α x) = -c * Q x x) := by
  intro h
  have := h v hv
  rw [hker, hI0] at this
  nlinarith

/-- **Nonempty instance (G-NONVACUOUS)**: the bridge `x ↦ x` from `(ℝ, x²)` to `(ℝ, −x²)`, `c = 1`. -/
theorem bridge_nonvacuous : ∀ x ∈ (Set.univ : Set ℝ), x ∈ (Set.univ : Set ℝ) → x ≠ 0 → 0 < x * x :=
  divisorial_bridge (V := ℝ) (W := ℝ) (fun x y => x * y) (fun x y => -(x * y)) id 1 one_pos Set.univ Set.univ
    Set.univ (fun x _ _ => by simp) (fun _ _ _ => trivial) (fun x _ _ h => h)
    (fun D _ hD => by have := mul_self_pos.mpr hD; linarith)

end GaiMua.Research.StandardConjectures.DivisorialBridge
