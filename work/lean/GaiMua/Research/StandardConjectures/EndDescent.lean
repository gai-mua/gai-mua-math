import GaiMua.Research.StandardConjectures.PurityToeplitz

/-!
# Descent from the End-type world, and the Frobenius-blindness of the intrinsic Tate part (M5, P5.3)

* `finite_descent` — positivity descends along an injective map that multiplies the form by a positive constant.
  Instances:
  - a finite surjective `f : S × S → X` (`f^*` on primitive classes, `deg f`, with `L_X` pulled back);
  - the HomDom construction: a dominant rational map `φ : S₁ ⇢ S₂` embeds `Hom(T₁, T₂)` into `End(T₁)` by
    `γ ↦ φ^* ∘ γ`, multiplying the trace form by `deg φ`.
* `nogo_intrinsic` — **no Frobenius datum sees the intrinsic Tate part.** On the Tate eigenspace of a fourfold the
  Frobenius is the identity, so every trace of every power is the dimension and purity holds. Two forms, `+1` and
  `−1` on a line (and `±I` on any rank), share all of these data. With T2-A-29 (finite local data are blind in
  corank `≥ 4`), positivity of the intrinsic Tate part cannot come from Frobenius data at any place. It must come from
  a correspondence into a world where the signs cancel, for instance the End-type world.
-/

namespace GaiMua.Research.StandardConjectures.EndDescent

/-- **Descent of positivity.** -/
theorem finite_descent {VX VY : Type*} [AddCommGroup VX] [Module ℚ VX] [AddCommGroup VY] [Module ℚ VY]
    (qX : LinearMap.BilinForm ℚ VX) (qY : LinearMap.BilinForm ℚ VY) (f : VX →ₗ[ℚ] VY) (dg : ℚ) (hdg : 0 < dg)
    (hiso : ∀ x, qY (f x) (f x) = dg * qX x x) (hinj : ∀ x, f x = 0 → x = 0) (P : Set VX) (PY : Set VY)
    (hP : ∀ x ∈ P, f x ∈ PY) (hY : ∀ y ∈ PY, y ≠ 0 → 0 < qY y y) : ∀ x ∈ P, x ≠ 0 → 0 < qX x x := by
  intro x hx h0
  have h1 : 0 < qY (f x) (f x) := hY _ (hP x hx) fun h => h0 (hinj x h)
  rw [hiso] at h1
  exact pos_of_mul_pos_right h1 hdg.le

/-- **Nonempty instance (G-NONVACUOUS)**: `x ↦ 2x` on `ℚ`, `deg = 4`. -/
theorem descent_nonvacuous : ∀ x ∈ (Set.univ : Set ℚ), x ≠ 0 → 0 < LinearMap.mul ℚ ℚ x x :=
  finite_descent (LinearMap.mul ℚ ℚ) (LinearMap.mul ℚ ℚ) ((2 : ℚ) • LinearMap.id) 4 (by norm_num)
    (fun x => by simp; ring) (fun x h => by simpa using h) Set.univ Set.univ (fun _ _ => trivial)
    (fun y _ hy => mul_self_pos.mpr hy)

/-- **No-go (certified): Frobenius-blindness of the intrinsic Tate part.** On a Tate line, `π = 1`: purity holds,
every power has trace `1` for both forms `q₊ = x²` and `q₋ = −x²`, both are `π`-invariant, and `q₋` is negative. -/
theorem nogo_intrinsic :
    (‖(1 : ℂ)‖ = 1) ∧ (∀ k : ℕ, ((1 : ℚ) ^ k = 1)) ∧
      (∀ x : ℚ, LinearMap.mul ℚ ℚ (1 * x) (1 * x) = LinearMap.mul ℚ ℚ x x) ∧
      (∀ x : ℚ, (-LinearMap.mul ℚ ℚ) (1 * x) (1 * x) = (-LinearMap.mul ℚ ℚ) x x) ∧
      (0 < LinearMap.mul ℚ ℚ 1 1) ∧ ((-LinearMap.mul ℚ ℚ) 1 1 < 0) := by
  refine ⟨by simp, fun k => one_pow k, fun x => by simp, fun x => by simp, by simp, by simp⟩

end GaiMua.Research.StandardConjectures.EndDescent
