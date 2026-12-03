module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import GaiMua.Core.Method.Library

/-!
# The positive-involution family (M4.5-3; `HODGE_SIGN` SG-03)

The positivity route to the Riemann hypothesis needs more than a sign: a positive-definite form `b` and an adjoint
`F†` with `F† F = c`. Then every eigenvalue of `F` has absolute value `√c`: if `F v = μ v`, `v ≠ 0`, then
`|μ|² b(v, v) = b(F v, F v) = b(v, F† F v) = c · b(v, v)`, and `b(v, v) > 0`. This is the algebra of the Rosati
involution in Weil's proof and of the Hodge-type standard conjecture on algebraic correspondences.

* `sound` (`[GM-MCL-001]`).
* `all_necessary` (`[GM-MCL-007]`): without positivity, the indefinite form `b(x, y) = x̄₀ y₁ + x̄₁ y₀` with
  `F = diag(2, ½)`, `F† = diag(½, 2)` has `F† F = 1` and an eigenvalue `2` — the countermodel `J` of SG-03; without the
  adjoint, `F = 2`, `F† = ½`; without the multiplier, `F = F† = 2`, `c = 1`.
* `nogo_trace_sign` — the certified no-go of M4.5-3: a form that is not positive cannot fill the role
  `positive-form`, even when the adjoint and the multiplier hold (the role is necessary).
-/

@[expose] public section

namespace GaiMua.Method.Involution

open ComplexConjugate

universe u

/-- An instance on a complex vector space `V`. -/
structure Inst (V : Type u) [AddCommGroup V] [Module ℂ V] where
  b : V → V → ℂ
  F : V →ₗ[ℂ] V
  Fd : V →ₗ[ℂ] V
  c : ℝ

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- Role 0: `b` is sesquilinear and positive definite. -/
def c0 (i : Inst V) : Prop :=
  (∀ (μ : ℂ) x y, i.b (μ • x) y = conj μ * i.b x y) ∧ (∀ (μ : ℂ) x y, i.b x (μ • y) = μ * i.b x y) ∧
    ∀ v, v ≠ 0 → (i.b v v).im = 0 ∧ 0 < (i.b v v).re
/-- Role 1: `F†` is the adjoint of `F` for `b`. -/
def c1 (i : Inst V) : Prop := ∀ x y, i.b (i.F x) y = i.b x (i.Fd y)
/-- Role 2: `F† F = c`. -/
def c2 (i : Inst V) : Prop := ∀ x, i.Fd (i.F x) = (i.c : ℂ) • x

variable (V) in
/-- The positive-involution skeleton. -/
def skeleton : Skeleton (Inst V) where
  decl := Library.involution
  certs i := [c0 i, c1 i, c2 i]
  certs_length _ := rfl
  concl i := ∀ (μ : ℂ) v, v ≠ 0 → i.F v = μ • v → ‖μ‖ ^ 2 = i.c
  sound i h := by
    obtain ⟨⟨hl, hr, hpos⟩, hadj, hmul⟩ := certified3.1 h
    intro μ v hv hF
    have e1 : i.b (i.F v) (i.F v) = conj μ * (μ * i.b v v) := by rw [hF, hl, hr]
    have e2 : i.b (i.F v) (i.F v) = (i.c : ℂ) * i.b v v := by rw [hadj, hmul, hr]
    have hb : i.b v v ≠ 0 := fun h0 => by
      have := (hpos v hv).2
      rw [h0, Complex.zero_re] at this
      exact lt_irrefl 0 this
    have e3 : ((‖μ‖ ^ 2 : ℝ) : ℂ) * i.b v v = (i.c : ℂ) * i.b v v := by
      rw [← e2, e1, ← mul_assoc, Complex.conj_mul']
      push_cast
      ring
    exact_mod_cast mul_right_cancel₀ hb e3

/-- **Soundness of the positive-involution method.** -/
@[gaimua_req "GM-MCL-001"]
theorem sound (i : Inst V) (h : (skeleton V).Certified i) :
    ∀ (μ : ℂ) v, v ≠ 0 → i.F v = μ • v → ‖μ‖ ^ 2 = i.c :=
  (skeleton V).apply i h

/-! ## The negative controls, on `ℂ²` -/

/-- The standard positive form `Σ x̄ᵢ yᵢ`. -/
def std (x y : Fin 2 → ℂ) : ℂ := conj (x 0) * y 0 + conj (x 1) * y 1

/-- The indefinite form `J`: `x̄₀ y₁ + x̄₁ y₀`. -/
def jform (x y : Fin 2 → ℂ) : ℂ := conj (x 0) * y 1 + conj (x 1) * y 0

theorem std_c0 : (∀ (μ : ℂ) x y, std (μ • x) y = conj μ * std x y) ∧ (∀ (μ : ℂ) x y, std x (μ • y) = μ * std x y) ∧
    ∀ v : Fin 2 → ℂ, v ≠ 0 → (std v v).im = 0 ∧ 0 < (std v v).re := by
  refine ⟨fun μ x y => by simp [std]; ring, fun μ x y => by simp [std]; ring, fun v hv => ?_⟩
  have e : std v v = ((‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
    simp only [std, Complex.conj_mul']
    push_cast
    ring
  rw [e, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  by_contra hle
  push Not at hle
  have h0 : ‖v 0‖ = 0 := by nlinarith [norm_nonneg (v 0), norm_nonneg (v 1)]
  have h1 : ‖v 1‖ = 0 := by nlinarith [norm_nonneg (v 0), norm_nonneg (v 1)]
  apply hv
  funext j
  fin_cases j
  · exact norm_eq_zero.mp h0
  · exact norm_eq_zero.mp h1

/-- `diag(s, t)` on `ℂ²`. -/
noncomputable def diag (s t : ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := Matrix.toLin' (Matrix.diagonal ![s, t])

theorem diag_apply (s t : ℂ) (x : Fin 2 → ℂ) : diag s t x = ![s * x 0, t * x 1] := by
  funext j
  fin_cases j <;> simp [diag, Matrix.mulVec_diagonal]

theorem e0_ne : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 0

/-- **Every role of the positive-involution method is necessary** (on `ℂ²`). -/
@[gaimua_req "GM-MCL-007"]
theorem all_necessary : AllNecessary (skeleton (Fin 2 → ℂ)) := by
  intro r
  match r with
  | ⟨0, _⟩ =>
    refine ⟨⟨jform, diag 2 (1 / 2), diag (1 / 2) 2, 1⟩, fun r' hr => ?_, fun h => ?_⟩
    · match r' with
      | ⟨0, _⟩ => exact absurd rfl hr
      | ⟨1, _⟩ =>
        refine show c1 _ from fun x y => ?_
        simp only [diag_apply, jform, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_div₀, map_one,
          map_ofNat]
        norm_num
        ring
      | ⟨2, _⟩ =>
        refine show c2 _ from fun x => ?_
        rw [diag_apply, diag_apply]
        funext j
        fin_cases j <;> simp
    · have := h 2 ![1, 0] e0_ne (by rw [diag_apply]; funext j; fin_cases j <;> simp)
      norm_num at this
  | ⟨1, _⟩ =>
    refine ⟨⟨std, (2 : ℂ) • LinearMap.id, (1 / 2 : ℂ) • LinearMap.id, 1⟩, fun r' hr => ?_, fun h => ?_⟩
    · match r' with
      | ⟨0, _⟩ => exact std_c0
      | ⟨1, _⟩ => exact absurd rfl hr
      | ⟨2, _⟩ =>
        refine show c2 _ from fun x => ?_
        simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, Complex.ofReal_one]
        norm_num
    · have := h 2 ![1, 0] e0_ne (by simp)
      norm_num at this
  | ⟨2, _⟩ =>
    refine ⟨⟨std, (2 : ℂ) • LinearMap.id, (2 : ℂ) • LinearMap.id, 1⟩, fun r' hr => ?_, fun h => ?_⟩
    · match r' with
      | ⟨0, _⟩ => exact std_c0
      | ⟨1, _⟩ =>
        refine show c1 _ from fun x y => ?_
        simp only [LinearMap.smul_apply, LinearMap.id_apply, std_c0.1, std_c0.2.1, map_ofNat]
      | ⟨2, _⟩ => exact absurd rfl hr
    · have := h 2 ![1, 0] e0_ne (by simp)
      norm_num at this

/-- **The certified no-go (M4.5-3).** A form that is not positive — the trace-sign stand-in, here the indefinite `J` —
cannot fill the role `positive-form`: with the adjoint and the multiplier certified, the conclusion fails, so no
proof of the role exists for it. -/
@[gaimua_req "GM-MCL-007"]
theorem nogo_trace_sign :
    ¬ c0 (⟨jform, diag 2 (1 / 2), diag (1 / 2) 2, 1⟩ : Inst (Fin 2 → ℂ)) ∧
      c1 (⟨jform, diag 2 (1 / 2), diag (1 / 2) 2, 1⟩ : Inst (Fin 2 → ℂ)) ∧
      c2 (⟨jform, diag 2 (1 / 2), diag (1 / 2) 2, 1⟩ : Inst (Fin 2 → ℂ)) := by
  have h1 : c1 (⟨jform, diag 2 (1 / 2), diag (1 / 2) 2, 1⟩ : Inst (Fin 2 → ℂ)) := fun x y => by
    simp only [diag_apply, jform, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_div₀, map_one,
          map_ofNat]
    norm_num
    ring
  have h2 : c2 (⟨jform, diag 2 (1 / 2), diag (1 / 2) 2, 1⟩ : Inst (Fin 2 → ℂ)) := fun x => by
    rw [diag_apply, diag_apply]
    funext j
    fin_cases j <;> simp
  refine ⟨fun h0 => ?_, h1, h2⟩
  have := sound (V := Fin 2 → ℂ) ⟨jform, diag 2 (1 / 2), diag (1 / 2) 2, 1⟩
    ((skeleton (Fin 2 → ℂ)).certified_iff _ |>.2 fun r => by
      match r with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ => exact h1
      | ⟨2, _⟩ => exact h2) 2 ![1, 0] e0_ne (by rw [diag_apply]; funext j; fin_cases j <;> simp)
  norm_num at this

/-- **Nonempty instance (G-NONVACUOUS):** the standard form with `F = F† = 1`, `c = 1` certifies every role. -/
theorem nonvacuous : (skeleton (Fin 2 → ℂ)).Certified ⟨std, LinearMap.id, LinearMap.id, 1⟩ :=
  certified3.2 ⟨std_c0, fun _ _ => rfl, fun x => by simp⟩

end GaiMua.Method.Involution
