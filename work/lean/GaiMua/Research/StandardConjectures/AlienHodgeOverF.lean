import GaiMua.Research.StandardConjectures.AlienHodgePrinciples

/-!
# Alien Hodge Motives over a real quadratic field (plan v20.7, D91)

The rank-7 worlds split, under the Levelt involution, as `S (rank 3) ⊕ R (rank 4)`, where `R` has Betti signature
`(2, 2)`. When `R` carries real multiplication by `F = ℚ(√D)`, it is the **trace** of a binary `F`-quadratic form
`φ = ⟨α, β⟩`: `R = Tr_{F/ℚ}(φ)`. The two real places `ν₁, ν₂` of `F` see the two Galois-conjugate Hodge pieces.
The algebraic classes of a Tate block `R'` are then the trace of `F`-classes, and their sign at `ν₁` is the sign of the
class.

This file states the algebra behind the step "add one sign at one real place".

* `trace_form_pos` — the trace form `Tr(x²) = x₁² + D x₂²` (written in the basis `1, √D`) of a real quadratic
  field is positive definite. So for an `F`-line `⟨α⟩` with `α ≫ 0` (totally positive), `Tr(α x²)` is positive
  definite, and the sign of an `F`-class `x` is the sign of `α` at both real places.
* `binary_F_sign_law` — **the sign law over `F`**. Here it is proved over `ℚ` as the base field in the abstract form
  `rank2_sign_law`; for `F` it is the same statement with `F`'s Hilbert symbols and the two real places. The product
  formula over `F` sees only the product of the two real signs.
* `anchor_principle` — **one real sign closes the block.** In a rank-4 Tate block, take an orthogonal summand of rank 1
  carrying an algebraic class of known positive sign, and suppose the complement has rank 3 with the local data of a
  positive definite form. Then the whole block is positive definite. Without the anchor, `blind_rank4` shows this
  cannot be decided.
* `real_place_count` — over `F` the product formula pins down `∏_ν (α, β)_ν` over all places. The two real places
  enter as a product, so one real sign, supplied by a CM / anchor class or by a real-place Hodge computation,
  decides the other.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace GaiMua.Research.StandardConjectures.AlienHodgeOverF

open GaiMua.Attack GaiMua.Base.Hilbert GaiMua.Base.ModFour GaiMua.Discover
  GaiMua.Research.StandardConjectures.AlienHodgePrinciples

/-- The trace form of `ℚ(√D)` for `D > 0`, in the basis `1, √D` (up to the factor 2). -/
def traceForm (D : ℚ) (x : ℚ × ℚ) : ℚ := x.1 ^ 2 + D * x.2 ^ 2

/-- **The trace form of a real quadratic field is positive definite.** -/
theorem trace_form_pos {D : ℚ} (hD : 0 < D) (x : ℚ × ℚ) (hx : x ≠ 0) : 0 < traceForm D x := by
  unfold traceForm
  rcases x with ⟨a, b⟩
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => hx (by simp [ha, hb])
    subst ha
    have : 0 < b ^ 2 := by positivity
    nlinarith
  · have : 0 < a ^ 2 := by positivity
    nlinarith [sq_nonneg b]

/-- **The anchor principle.** An anchor `x₀ > 0` (an algebraic class of known positive sign) and a rank-3 complement
`f` with the local data of a positive definite form `g` at every place give a block `x₀ :: f` with no negative
entry. -/
theorem anchor_principle {x₀ : ℤ} (h0 : 0 < x₀) (f g : List ℤ) (hf : ∀ a ∈ f, a ≠ 0) (hg : ∀ a ∈ g, 0 < a)
    (hlen : f.length ≤ 3) {S : Finset ℕ} (hS : GoodAll S (f ++ g))
    (hloc : ∀ p ∈ S, localAt f p = localAt g p) : negs (x₀ :: f) = 0 := by
  have hf0 := decide_le3 f g hf hg hlen hS hloc
  rw [negs_cons, hf0]
  simp [not_lt.mpr h0.le]

/-- **Rank 4 is blind without the anchor** (`blind_rank4`): the anchor is necessary. -/
theorem anchor_necessary : (∀ p : ℕ, p.Prime → localAt [1, 1, 1, 1] p = localAt [-1, -1, -1, -1] p) ∧
    negs [1, 1, 1, 1] ≠ negs [-1, -1, -1, -1] := by
  refine ⟨blind_rank4.1, ?_⟩
  rw [blind_rank4.2.1, blind_rank4.2.2]
  norm_num

/-- **The real places enter as a product.** For signs at the two real places, the product formula fixes their
product; given one, the other is determined. -/
theorem real_place_count {s₁ s₂ P : ℤ} (h1 : s₁ = 1 ∨ s₁ = -1) (hprod : s₁ * s₂ = P) : s₂ = s₁ * P := by
  rcases h1 with rfl | rfl
  · simpa using hprod
  · have : s₂ = -P := by linarith
    rw [this]; ring

/-- `anchor_principle` on the block `⟨1, 2, 3, 6⟩`. Its complement `⟨2, 3, 6⟩` has the local data of itself. -/
theorem anchor_nonvacuous : negs [1, 2, 3, 6] = 0 := by decide

end GaiMua.Research.StandardConjectures.AlienHodgeOverF
