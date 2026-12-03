import GaiMua.Research.StandardConjectures.Statements
import GaiMua.Research.StandardConjectures.Window

/-!
# The window on the faithful statement of the arithmetic summit (M5-5, A2/A4)

For the numerical ring `R` of a variety of dimension `d` and `2n ≤ d`:

* `primSub R n` — the primitive classes of codimension `n`, as a subspace;
* `qForm R n` — the Hodge-type form `a ↦ (−1)ⁿ deg(a² L^{d−2n})` on it, as a quadratic form over `ℚ`;
* `hodgeType_of_window` — **if `qForm R n` is nondegenerate, positive definite on a subspace of codimension at most
  3 of the primitive classes, and its negative index is divisible by 4, then `R.HodgeType n`.**

The three hypotheses are what the known results supply: nondegeneracy is the numerical Lefschetz decomposition in
codimension `n`; the positive subspace is a part whose positivity is known (for `S × S'`, the split classes,
`Products.split_hodge`; for an abelian variety, the Lefschetz classes, Milne); the divisibility is Ancona–Marmora
(Comment. Math. Helv. 2025) for varieties with a CM lifting. Each enters as a hypothesis, never as an axiom.
-/

set_option linter.unusedSectionVars false

namespace GaiMua.Research.StandardConjectures

namespace NRing

variable (R : NRing)

/-- The primitive classes of codimension `n`. -/
def primSub (n : ℕ) : Submodule ℚ R.A where
  carrier := {a | R.prim n a}
  zero_mem' := ⟨(R.gr n).zero_mem, by simp⟩
  add_mem' := fun ha hb => ⟨(R.gr n).add_mem ha.1 hb.1, by rw [mul_add, ha.2, hb.2, add_zero]⟩
  smul_mem' := fun c a ha => ⟨(R.gr n).smul_mem c ha.1, by rw [mul_smul_comm, ha.2, smul_zero]⟩

theorem q_bilin (n : ℕ) : ∃ B : LinearMap.BilinForm ℚ (R.primSub n), ∀ a b, B a b = R.q n a b :=
  ⟨LinearMap.mk₂ ℚ (fun a b => R.q n a b)
      (fun a a' b => by simp only [q, Submodule.coe_add, add_mul, map_add, mul_add])
      (fun c a b => by simp only [q, Submodule.coe_smul, smul_mul_assoc, map_smul, smul_eq_mul]; ring)
      (fun a b b' => by simp only [q, Submodule.coe_add, mul_add, add_mul, map_add])
      (fun c a b => by simp only [q, Submodule.coe_smul, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]; ring),
    fun _ _ => rfl⟩

/-- The Hodge-type form on the primitive classes, as a quadratic form. -/
noncomputable def qForm (n : ℕ) : QuadraticForm ℚ (R.primSub n) :=
  (Classical.choose (R.q_bilin n)).toQuadraticMap

theorem qForm_apply (n : ℕ) (a : R.primSub n) : R.qForm n a = R.q n a a := by
  simp only [qForm, LinearMap.BilinMap.toQuadraticMap_apply]
  exact Classical.choose_spec (R.q_bilin n) a a

/-- **The window on the Hodge-type conjecture.** -/
theorem hodgeType_of_window (n : ℕ) (hrad : (R.qForm n).radical = ⊥) (W : Submodule ℚ (R.primSub n))
    (hW : ∀ x ∈ W, x ≠ 0 → 0 < R.qForm n x)
    (hcodim : Module.finrank ℚ (R.primSub n) ≤ Module.finrank ℚ W + 3)
    (h4 : 4 ∣ sigNeg (R.qForm n)) : R.HodgeType n := by
  have hpos := Window.window_posDef (R.qForm n) hrad W hW hcodim h4
  intro _ a ha ha0
  have := hpos ⟨a, ha⟩ (fun h => ha0 (congrArg Subtype.val h))
  rwa [qForm_apply] at this

end NRing

/-- **The window on the arithmetic summit**: A4 holds for a fourfold whose codimension-2 Hodge-type form is
nondegenerate, has a positive subspace of codimension at most 3 among the primitive classes, and a negative index
divisible by 4. -/
theorem summitA4_of_window (R : NRing) (hrad : (R.qForm 2).radical = ⊥) (W : Submodule ℚ (R.primSub 2))
    (hW : ∀ x ∈ W, x ≠ 0 → 0 < R.qForm 2 x)
    (hcodim : Module.finrank ℚ (R.primSub 2) ≤ Module.finrank ℚ W + 3)
    (h4 : 4 ∣ sigNeg (R.qForm 2)) : SummitA4 R :=
  fun _ => R.hodgeType_of_window 2 hrad W hW hcodim h4

end GaiMua.Research.StandardConjectures
