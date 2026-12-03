import GaiMua.Research.StandardConjectures.Statements
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Kleiman's reductions and motivic domination in the faithful world (M5-1, M5-2)

* `h_alg` — B makes the degree operator algebraic: `h = ⁅L, Λ⁆`;
* `Ckun` — the Künneth-type statement: the projector onto each `Hⁱ` along the others is algebraic;
  `B_imp_C` — **B implies C** (Kleiman): the projector is a Lagrange polynomial in `h`;
* `domination_L` — **motivic domination with the hard role reduced**: an operator `Γ : H(X) → H(Y)` that composes
  algebraic operators of `Y` back into algebraic operators of `X` (through `Γᵗ`), with `Γᵗ Γ` invertible, and that
  intertwines the gradings and the Lefschetz operators, gives B for `X` from B for `Y`. The intertwining of the dual
  operators, an assumption of `GaiMua.Base.Motivic.domination`, is now a theorem (`intertwine_of_L`);
* `finite_cover` — the shape of the classical case: `Γ = f*`, `Γᵗ = f_*` with `f_* f* = deg f`.
-/

set_option linter.unusedSectionVars false

namespace GaiMua.Research.StandardConjectures

attribute [local instance] LieRing.ofAssociativeRing

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

namespace LWorld

variable (W : LWorld K)

/-- **Under B the degree operator is algebraic.** -/
theorem h_alg (hB : W.B) : W.h ∈ W.Alg := by
  have e : W.h = W.L * W.Λ - W.Λ * W.L := by rw [← W.triple.lie_e_f]; exact Ring.lie_def _ _
  rw [e]
  exact W.Alg.sub_mem (W.Alg.mul_mem W.L_alg hB) (W.Alg.mul_mem hB W.L_alg)

/-- **The Künneth-type standard conjecture C** (in the form of projectors onto the `Hⁱ`). -/
def Ckun : Prop :=
  ∀ i < 2 * W.d + 1, ∃ p ∈ W.Alg, (∀ x ∈ W.Hdeg i, p x = x) ∧
    ∀ j < 2 * W.d + 1, j ≠ i → ∀ x ∈ W.Hdeg j, p x = 0

/-- The Lagrange polynomial that is `1` at `i − d` and `0` at the other `j − d`, `j ≤ 2d`. -/
noncomputable def lagrange (i : ℕ) : K[X] :=
  ∏ j ∈ (Finset.range (2 * W.d + 1)).erase i, Polynomial.C (((i : K) - j)⁻¹) * (X - Polynomial.C ((j : K) - W.d))

theorem eval_lagrange_self (i : ℕ) : (W.lagrange i).eval ((i : K) - W.d) = 1 := by
  unfold lagrange
  rw [eval_prod]
  apply Finset.prod_eq_one
  intro j hj
  have hji : (i : K) - j ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (Finset.ne_of_mem_erase hj).symm
  simp only [eval_mul, eval_C, eval_sub, eval_X]
  rw [show (i : K) - W.d - (j - W.d) = i - j by ring]
  exact inv_mul_cancel₀ hji

theorem eval_lagrange_other (i j : ℕ) (hj : j < 2 * W.d + 1) (hji : j ≠ i) :
    (W.lagrange i).eval ((j : K) - W.d) = 0 := by
  unfold lagrange
  rw [eval_prod]
  apply Finset.prod_eq_zero (i := j)
  · exact Finset.mem_erase.mpr ⟨hji, Finset.mem_range.mpr hj⟩
  · simp

/-- A polynomial in an operator acts on an eigenspace by its value. -/
theorem aeval_on_eigenspace (f : Module.End K W.H) (p : K[X]) (μ : K) (x : W.H)
    (hx : x ∈ Module.End.eigenspace f μ) : aeval f p x = p.eval μ • x := by
  by_cases h0 : x = 0
  · simp [h0]
  · exact Module.End.aeval_apply_of_hasEigenvector ⟨hx, h0⟩

/-- **B implies C** (Kleiman). -/
theorem B_imp_C (hB : W.B) : W.Ckun := by
  intro i _
  refine ⟨aeval W.h (W.lagrange i), ?_, ?_, ?_⟩
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (W.h_alg hB))
      (Polynomial.aeval_mem_adjoin_singleton K W.h)
  · intro x hx
    rw [aeval_on_eigenspace W W.h _ _ x hx, eval_lagrange_self, one_smul]
  · intro j hj hji x hx
    rw [aeval_on_eigenspace W W.h _ _ x hx, eval_lagrange_other W i j hj hji, zero_smul]

end LWorld

/-! ## Motivic domination, faithful form -/

/-- **Motivic domination with the hard role reduced to `L`.** -/
theorem domination_L (X Y : LWorld K) (Γ : X.H →ₗ[K] Y.H) (Γt : Y.H →ₗ[K] X.H)
    (hcomp : ∀ u ∈ Y.Alg, Γt ∘ₗ u ∘ₗ Γ ∈ X.Alg) (hT : IsUnit (Γt ∘ₗ Γ : Module.End K X.H))
    (hh : Γ ∘ₗ X.h = Y.h ∘ₗ Γ) (hL : Γ ∘ₗ X.L = Y.L ∘ₗ Γ) (hY : Y.B) : X.B := by
  have hΛ := intertwine_of_L X.triple Y.triple Γ hh hL
  haveI : FiniteDimensional K X.toWeil.H := X.fd
  exact GaiMua.Base.Motivic.domination X.toWeil Y.toWeil Γ Γt hcomp hT hΛ.symm hY

/-- **The finite-cover shape**: `Γ = f*`, `Γᵗ = f_*`, `f_* f* = n` with `n ≠ 0`, `f*` compatible with the grading and
the polarizations, `f_* u f*` algebraic for algebraic `u`: B for the cover gives B for the base. -/
theorem finite_cover (X Y : LWorld K) (pull : X.H →ₗ[K] Y.H) (push : Y.H →ₗ[K] X.H) (n : ℕ) (hn : n ≠ 0)
    (hproj : push ∘ₗ pull = (n : K) • LinearMap.id) (hcomp : ∀ u ∈ Y.Alg, push ∘ₗ u ∘ₗ pull ∈ X.Alg)
    (hh : pull ∘ₗ X.h = Y.h ∘ₗ pull) (hL : pull ∘ₗ X.L = Y.L ∘ₗ pull) (hY : Y.B) : X.B := by
  refine domination_L X Y pull push hcomp ?_ hh hL hY
  rw [hproj]
  have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hu : IsUnit (algebraMap K (Module.End K X.H) (n : K)) := (IsUnit.mk0 _ hn').map _
  rw [Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id] at hu
  exact hu

end GaiMua.Research.StandardConjectures
