module

public import Mathlib.Analysis.Complex.Basic
public import GaiMua.Core.Method.Library

/-!
# The integrality family: a nonzero integer is not small (M4.5-4)

The size step of the Stepanov-type arguments over number fields (Thue; Siegel; the slope inequality of Bost used in
the RH/GRH formalization): an integral object that does not vanish has size at least one. Its zero-dimensional form,
in `ℤ[i]`: a nonzero Gaussian integer has absolute value at least `1`.

* `sound` (`[GM-MCL-001]`).
* `all_necessary` (`[GM-MCL-007]`): without integrality, `x = ½`; without nonvanishing, `x = 0`.
* `rational_integer_instance` — the toy instance in `ℤ` (imaginary part zero).
-/

@[expose] public section

namespace GaiMua.Method.Integrality

/-- An instance: a complex number. -/
structure Inst where
  x : ℂ

/-- Role 0: `x` lies in `ℤ[i]`. -/
def c0 (i : Inst) : Prop := ∃ m n : ℤ, i.x = (m : ℂ) + (n : ℂ) * Complex.I
/-- Role 1: `x ≠ 0`. -/
def c1 (i : Inst) : Prop := i.x ≠ 0

/-- The integrality skeleton. -/
def skeleton : Skeleton Inst where
  decl := Library.integrality
  certs i := [c0 i, c1 i]
  certs_length _ := rfl
  concl i := 1 ≤ ‖i.x‖
  sound i h := by
    obtain ⟨⟨m, n, hx⟩, hne⟩ := certified2.1 h
    have hsq : ‖i.x‖ ^ 2 = (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hx]
      have := Complex.normSq_add_mul_I (m : ℝ) (n : ℝ)
      push_cast at this ⊢
      rw [this]
    have hmn : m ≠ 0 ∨ n ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hne
      rw [hx, hc.1, hc.2]
      simp
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
      rcases hmn with hm | hn
      · have : (1 : ℤ) ≤ m ^ 2 := by
          have := Int.one_le_abs hm
          nlinarith [sq_abs m]
        have := (Int.cast_le (R := ℝ)).mpr this
        push_cast at this
        nlinarith [sq_nonneg (n : ℝ)]
      · have : (1 : ℤ) ≤ n ^ 2 := by
          have := Int.one_le_abs hn
          nlinarith [sq_abs n]
        have := (Int.cast_le (R := ℝ)).mpr this
        push_cast at this
        nlinarith [sq_nonneg (m : ℝ)]
    nlinarith [norm_nonneg i.x]

/-- **Soundness of the integrality method.** -/
@[gaimua_req "GM-MCL-001"]
theorem sound (i : Inst) (h : skeleton.Certified i) : 1 ≤ ‖i.x‖ := skeleton.apply i h

/-- **Every role of the integrality method is necessary.** -/
@[gaimua_req "GM-MCL-007"]
theorem all_necessary : AllNecessary skeleton := by
  intro r
  match r with
  | ⟨0, _⟩ =>
    refine ⟨⟨1 / 2⟩, fun r' hr => ?_, fun h => ?_⟩
    · match r' with
      | ⟨0, _⟩ => exact absurd rfl hr
      | ⟨1, _⟩ => exact show c1 _ by simp [c1]
    · have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
      change 1 ≤ ‖(1 / 2 : ℂ)‖ at h
      rw [this] at h
      norm_num at h
  | ⟨1, _⟩ =>
    refine ⟨⟨0⟩, fun r' hr => ?_, fun h => ?_⟩
    · match r' with
      | ⟨0, _⟩ => exact show c0 _ from ⟨0, 0, by simp⟩
      | ⟨1, _⟩ => exact absurd rfl hr
    · change 1 ≤ ‖(0 : ℂ)‖ at h
      norm_num at h

/-- **The toy instance in `ℤ`:** a nonzero rational integer has absolute value at least one. -/
theorem rational_integer_instance (m : ℤ) (hm : m ≠ 0) : 1 ≤ ‖(m : ℂ)‖ :=
  sound ⟨m⟩ ((skeleton.certified_iff _).2 fun r => by
    match r with
    | ⟨0, _⟩ => exact show c0 _ from ⟨m, 0, by simp⟩
    | ⟨1, _⟩ => exact show c1 _ from by simpa [c1] using hm)

end GaiMua.Method.Integrality
