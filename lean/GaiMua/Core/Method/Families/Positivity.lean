module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Ring.Int
public import GaiMua.Core.Method.Library

/-!
# The positivity-forcing family (a binary form that is never negative)

A quadratic form `Q(r, s) = α r² + β r s + γ s²` on the span of two classes is nonnegative at every point of the
span, and the quantity to be bounded is its cross coefficient `β`. Then `β² ≤ 4 α γ`. The proof only evaluates the
form at points of the span — `(−(γ + 1), β)` when `α = 0`, and `(−β, 2α)` otherwise, where
`Q(−β, 2α) = α (4 α γ − β²)` — so it holds in every ordered commutative ring, for a span with integer points only
(divisors on a surface, as in Weil's proof through Castelnuovo–Severi) as well as for a real inner product space
(Cauchy–Schwarz).

* `sound`: the soundness metatheorem (`[GM-MCL-001]`).
* `all_necessary` (`[GM-MCL-007]`): without positivity, `α = γ = 0`, `β = 1` gives `1 > 0`; without the
  identification of the measured quantity, the form `r² + s²` with measured value `5` gives `25 > 4`.
-/

@[expose] public section

namespace GaiMua.Method.Positivity

universe u

variable {R : Type u} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- An instance: the three coefficients of the form and the measured quantity. -/
structure Inst (R : Type u) where
  α : R
  β : R
  γ : R
  measured : R

/-- The form at a point of the span. -/
def form (i : Inst R) (r s : R) : R := i.α * r * r + i.β * r * s + i.γ * s * s

/-- The core of the method: a binary form that is never negative has discriminant at most zero. -/
theorem core (α β γ : R) (h : ∀ r s : R, 0 ≤ α * r * r + β * r * s + γ * s * s) : β ^ 2 ≤ 4 * α * γ := by
  have hα : 0 ≤ α := by simpa using h 1 0
  rcases eq_or_lt_of_le hα with h0 | hpos
  · have hq := h (-(γ + 1)) β
    rw [← h0] at hq ⊢
    nlinarith [sq_nonneg β]
  · have hq := h (-β) (2 * α)
    have hfac : α * (-β) * (-β) + β * (-β) * (2 * α) + γ * (2 * α) * (2 * α) = α * (4 * α * γ - β ^ 2) := by ring
    rw [hfac] at hq
    have := nonneg_of_mul_nonneg_right (by linarith [hq] : 0 ≤ α * (4 * α * γ - β ^ 2)) hpos
    linarith

/-- Role 0: the form is nonnegative on the span. -/
def c0 (i : Inst R) : Prop := ∀ r s : R, 0 ≤ form i r s
/-- Role 1: the measured quantity is the cross coefficient. -/
def c1 (i : Inst R) : Prop := i.measured = i.β

variable (R) in
/-- The positivity-forcing skeleton over an ordered commutative ring. -/
def skeleton : Skeleton (Inst R) where
  decl := Library.positivity
  certs i := [c0 i, c1 i]
  certs_length _ := rfl
  concl i := i.measured ^ 2 ≤ 4 * i.α * i.γ
  sound i h := by
    obtain ⟨hpos, hm⟩ := certified2.1 h
    rw [show i.measured = i.β from hm]
    exact core i.α i.β i.γ hpos

/-- **Soundness of the positivity method.** A form nonnegative on the span, measured by its cross coefficient,
forces `measured² ≤ 4 α γ`. -/
@[gaimua_req "GM-MCL-001"]
theorem sound (i : Inst R) (h : (skeleton R).Certified i) : i.measured ^ 2 ≤ 4 * i.α * i.γ :=
  (skeleton R).apply i h

/-- **Every role of the positivity method is necessary** (in the integer world). -/
@[gaimua_req "GM-MCL-007"]
theorem all_necessary : AllNecessary (skeleton ℤ) := by
  intro r
  match r with
  | ⟨0, _⟩ =>
    refine ⟨⟨0, 1, 0, 1⟩, fun r' hr => ?_, fun h => by norm_num [skeleton] at h⟩
    match r' with
    | ⟨0, _⟩ => exact absurd rfl hr
    | ⟨1, _⟩ => exact show c1 _ from rfl
  | ⟨1, _⟩ =>
    refine ⟨⟨1, 0, 1, 5⟩, fun r' hr => ?_, fun h => by norm_num [skeleton] at h⟩
    match r' with
    | ⟨0, _⟩ => exact show c0 _ from fun r s => by simp only [form]; nlinarith [sq_nonneg r, sq_nonneg s]
    | ⟨1, _⟩ => exact absurd rfl hr

end GaiMua.Method.Positivity
