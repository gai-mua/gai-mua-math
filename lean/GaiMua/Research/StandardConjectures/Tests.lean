import GaiMua.Research.StandardConjectures.Models

/-!
# The adversarial variants of M5-0 (test 5)

Each misstatement of a summit is separated from the faithful statement on a concrete model:

* `declared_lambda_unfaithful` — the M4.5 base form (`Λ` a declared datum) is not a statement about `(H, L, Alg)`:
  on `ℚ²` with `Alg = ℚ[L]`, declaring `Λ = 0` makes it true, while the faithful world (`Λ` completing the
  `sl₂`-triple) makes it false; and `0` completes no triple (`zero_not_triple`);
* `wrong_exponent` — B with `L^{d−i+1}` in place of `L^{d−i}` fails on `ℙ¹`, where B holds;
* `drop_primitive` — positivity of `q` on all classes of codimension 1, not only the primitive ones, fails on
  `ℙ¹ × ℙ¹` (at `L`), where the Hodge-type statement holds;
* `drop_sign` — dropping `(−1)ⁿ` fails on `ℙ¹ × ℙ¹` (at `x − y`).
-/

set_option linter.unusedSectionVars false

namespace GaiMua.Research.StandardConjectures

attribute [local instance] LieRing.ofAssociativeRing

/-- `0` completes no `sl₂`-triple with the grading and `L` of `ℙ¹`. -/
theorem zero_not_triple : ¬ IsSl2Triple sh se (0 : Module.End ℚ (Fin 2 → ℚ)) := by
  intro t
  have := t.lie_e_f
  rw [lie_zero] at this
  exact std_triple.h_ne_zero this.symm

/-- **The declared-`Λ` form is unfaithful.** -/
theorem declared_lambda_unfaithful :
    GaiMua.Base.WeilCohomology.B
      ({ H := Fin 2 → ℚ, Alg := Algebra.adjoin ℚ {se}, L := se, Λ := 0, L_alg := Algebra.subset_adjoin rfl } :
        GaiMua.Base.WeilCohomology.Weil ℚ) ∧ ¬ P1lean.B :=
  ⟨Subalgebra.zero_mem _, P1lean_not_B⟩

/-- B in degree `i` with the exponent `d − i + 1`. -/
def BdegWrong (W : LWorld ℚ) (i : ℕ) : Prop :=
  i ≤ W.d ∧ ∃ u ∈ W.Alg, (∀ x ∈ W.Hdeg i, u ((W.L ^ (W.d - i + 1)) x) = x)

/-- **The wrong exponent is separated**: B holds on `ℙ¹` in degree 0, the variant does not. -/
theorem wrong_exponent : P1.Bdeg 0 ∧ ¬ BdegWrong P1 0 := by
  refine ⟨P1_Bdeg0, ?_⟩
  rintro ⟨-, u, -, hu⟩
  have he1 : (Pi.single 1 1 : Fin 2 → ℚ) ∈ P1.Hdeg 0 := by
    show _ ∈ Module.End.eigenspace sh _
    rw [Module.End.mem_eigenspace_iff, sh_e1]; norm_num
  have h := hu _ he1
  have hL2 : (se ^ (1 - 0 + 1)) (Pi.single 1 1 : Fin 2 → ℚ) = 0 := by
    rw [show 1 - 0 + 1 = 2 from rfl, pow_two, Module.End.mul_apply, se_apply, se_apply]
    funext k; fin_cases k <;> simp
  change u ((se ^ (1 - 0 + 1)) (Pi.single 1 1)) = Pi.single 1 1 at h
  rw [hL2, map_zero] at h
  have := congrFun h 1
  simp at this
  exact zero_ne_one this

/-- Positivity on every class of codimension 1. -/
def HodgeNoPrim (R : NRing) : Prop := ∀ a ∈ R.gr 1, a ≠ 0 → 0 < R.q 1 a a

/-- **Dropping primitivity is separated** on `ℙ¹ × ℙ¹`. -/
theorem drop_primitive : S.HodgeType 1 ∧ ¬ HodgeNoPrim S := by
  refine ⟨S_hodge1, fun h => ?_⟩
  have hL : mk 0 1 1 0 ∈ S.gr 1 := by change _ ∈ sgr 1; rw [mem_sgr]; simp
  have hne : mk 0 1 1 0 ≠ 0 := fun h0 => by simpa using congrArg cq h0
  have := h _ hL hne
  change 0 < (-1) ^ 1 * ((1 : ℚ) • sdeg) (mk 0 1 1 0 * mk 0 1 1 0 * mk 0 1 1 0 ^ (2 - 2 * 1)) at this
  simp [sdeg] at this
  norm_num at this

/-- Positivity without the sign `(−1)ⁿ`. -/
def HodgeNoSign (R : NRing) : Prop :=
  ∀ a, R.prim 1 a → a ≠ 0 → 0 < R.deg (a * a * R.L ^ (R.d - 2 * 1))

/-- **Dropping the sign is separated** on `ℙ¹ × ℙ¹`. -/
theorem drop_sign : S.HodgeType 1 ∧ ¬ HodgeNoSign S := by
  refine ⟨S_hodge1, fun h => ?_⟩
  have hp : S.prim 1 (mk 0 1 (-1) 0) := by
    refine ⟨?_, ?_⟩
    · change mk 0 1 (-1) 0 ∈ sgr 1; rw [mem_sgr]; simp
    · change mk 0 1 1 0 ^ (2 + 1 - 2 * 1) * mk 0 1 (-1) 0 = 0
      exact ext4 (by simp [pow_one]) (by simp [pow_one]) (by simp [pow_one]) (by simp [pow_one])
  have hne : mk 0 1 (-1) 0 ≠ 0 := fun h0 => by simpa using congrArg cq h0
  have := h _ hp hne
  change 0 < ((1 : ℚ) • sdeg) (mk 0 1 (-1) 0 * mk 0 1 (-1) 0 * mk 0 1 1 0 ^ (2 - 2 * 1)) at this
  simp [sdeg] at this
  norm_num at this

end GaiMua.Research.StandardConjectures
