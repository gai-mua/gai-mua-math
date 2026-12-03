import GaiMua.Research.StandardConjectures.Sl2Unique
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Lemmas extracted from the tools for the standard conjectures (plan v19.1 U5, D82)

Statements written by the session model (design:R3); proofs written by the session model (R3, after the engine's attempts failed) and checked by the kernel; provenance in out/m5/cycles/v19-build.

* `pos_of_mod4` — with Ancona–Marmora's s₋ ≡ 0 mod 4, a rank-3 block of positive discriminant is definite;
* `smul_id_of_irreducible`, `definite_of_irreducible` — the compact-action Gram principle (Schur over ℝ);
* `lambda_closure` — Λ is carried along by invertible algebraic maps that preserve the grading and the Lefschetz operators.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GaiMua.Research.StandardConjectures.ToolLemmas

open GaiMua.Research.StandardConjectures Module.End

/-- **Mod 4 fixes the sign of a small block (Ancona–Marmora, CMH 2025, applied).** A real diagonal form of rank 3 with positive discriminant whose number of negative entries is divisible by 4 is positive definite. -/
theorem pos_of_mod4 (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hdisc : 0 < a * b * c) (h4 : 4 ∣ ((if a < 0 then 1 else 0) + (if b < 0 then 1 else 0) + (if c < 0 then 1 else 0) : ℕ)) : 0 < a ∧ 0 < b ∧ 0 < c := by
  rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2 <;>
    rcases lt_or_gt_of_ne hc with h3 | h3 <;>
    first
    | exact ⟨h1, h2, h3⟩
    | (simp [h1, h2, h3, not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr h3.le] at h4)

/-- **An invariant form on an irreducible orthogonal representation is a multiple of the inner product (Schur over ℝ).** A symmetric operator commuting with a set of maps that has no invariant subspace other than ⊥ and ⊤ is a scalar. -/
theorem smul_id_of_irreducible {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric) (S : Set (V →ₗ[ℝ] V)) (hcomm : ∀ g ∈ S, g ∘ₗ T = T ∘ₗ g) (hirr : ∀ W : Submodule ℝ V, (∀ g ∈ S, ∀ x ∈ W, g x ∈ W) → W = ⊥ ∨ W = ⊤) : ∃ c : ℝ, T = c • LinearMap.id := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, Module.End.HasEigenvalue T c := ⟨_, hT.hasEigenvalue_iSup_of_finiteDimensional⟩
  have hinv : ∀ g ∈ S, ∀ x ∈ Module.End.eigenspace T c, g x ∈ Module.End.eigenspace T c := by
    intro g hg x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have h1 := LinearMap.congr_fun (hcomm g hg) x
    simp only [LinearMap.comp_apply] at h1
    rw [← h1, hx, map_smul]
  rcases hirr _ hinv with h | h
  · exact absurd h (Module.End.hasEigenvalue_iff.mp hc)
  · refine ⟨c, LinearMap.ext fun v => ?_⟩
    have hv : v ∈ Module.End.eigenspace T c := h ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at hv
    simpa using hv

/-- **Compact-action Gram principle.** Under the hypotheses of `smul_id_of_irreducible`, one positive value of the form makes it positive definite. -/
theorem definite_of_irreducible {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric) (S : Set (V →ₗ[ℝ] V)) (hcomm : ∀ g ∈ S, g ∘ₗ T = T ∘ₗ g) (hirr : ∀ W : Submodule ℝ V, (∀ g ∈ S, ∀ x ∈ W, g x ∈ W) → W = ⊥ ∨ W = ⊤) (v₀ : V) (hv₀ : 0 < inner ℝ (T v₀) v₀) : ∀ v : V, v ≠ 0 → 0 < inner ℝ (T v) v := by
  obtain ⟨c, hcT⟩ := smul_id_of_irreducible T hT S hcomm hirr
  have key : ∀ w : V, inner ℝ (T w) w = c * ‖w‖ ^ 2 := by
    intro w
    rw [hcT, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hc : 0 < c := by
    rw [key] at hv₀
    by_contra hneg
    push Not at hneg
    nlinarith [sq_nonneg ‖v₀‖, mul_nonneg (neg_nonneg.mpr hneg) (sq_nonneg ‖v₀‖)]
  intro v hv
  rw [key]
  exact mul_pos hc (pow_pos (norm_pos_iff.mpr hv) 2)

/-- **Λ moves with algebraic symmetries (the closure step of the LLV route to B).** If an algebra of correspondences contains Λ for one Lefschetz operator e, and contains an invertible φ (with inverse ψ) that preserves the grading and carries e to e', then it contains the Λ of e'. This is the step by which hyperholomorphic sheaves and derived equivalences (Charles–Markman, Foster, Hartlieb–Shah) spread algebraicity of Λ. -/
theorem lambda_closure {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {h e f e' f' : Module.End K V} (t : @IsSl2Triple (Module.End K V) LieRing.ofAssociativeRing h e f) (t' : @IsSl2Triple (Module.End K V) LieRing.ofAssociativeRing h e' f') (A : Subalgebra K (Module.End K V)) (φ ψ : Module.End K V) (hφ : φ ∈ A) (hψ : ψ ∈ A) (hf : f ∈ A) (hφψ : φ * ψ = 1) (hh : φ * h = h * φ) (he : φ * e = e' * φ) : f' ∈ A := by
  let _ : LieRing (Module.End K V) := LieRing.ofAssociativeRing
  have hψφ : ψ * φ = 1 := mul_eq_one_comm.mp hφψ
  have he' : e' = φ * e * ψ := by
    calc e' = e' * (φ * ψ) := by rw [hφψ, mul_one]
      _ = e' * φ * ψ := (mul_assoc _ _ _).symm
      _ = φ * e * ψ := by rw [← he]
  have hh' : h = φ * h * ψ := by
    calc h = h * (φ * ψ) := by rw [hφψ, mul_one]
      _ = h * φ * ψ := (mul_assoc _ _ _).symm
      _ = φ * h * ψ := by rw [← hh]
  have cm : ∀ x y : Module.End K V, (φ * x * ψ) * (φ * y * ψ) = φ * (x * y) * ψ := by
    intro x y
    calc (φ * x * ψ) * (φ * y * ψ) = φ * x * (ψ * φ) * y * ψ := by simp only [mul_assoc]
      _ = φ * (x * y) * ψ := by rw [hψφ, mul_one]; simp only [mul_assoc]
  have cb : ∀ x y : Module.End K V, ⁅φ * x * ψ, φ * y * ψ⁆ = φ * ⁅x, y⁆ * ψ := by
    intro x y
    rw [Ring.lie_def, Ring.lie_def, cm, cm, mul_sub, sub_mul]
  have key : IsSl2Triple h e' (φ * f * ψ) :=
    { h_ne_zero := t.h_ne_zero
      lie_e_f := by rw [he', cb, t.lie_e_f, ← hh']
      lie_h_e_nsmul := by
        rw [he', hh', cb, t.lie_h_e_nsmul, mul_smul_comm, smul_mul_assoc]
      lie_h_f_nsmul := by
        rw [hh', cb, t.lie_h_f_nsmul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc] }
  rw [lambda_unique t' key]
  exact A.mul_mem (A.mul_mem hφ hf) hψ

/-- **G-NONVACUOUS** for `pos_of_mod4`: the form ⟨1, 1, 1⟩. -/
theorem pos_of_mod4_nonvacuous : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 :=
  pos_of_mod4 1 1 1 one_ne_zero one_ne_zero one_ne_zero (by norm_num) (by norm_num)

end GaiMua.Research.StandardConjectures.ToolLemmas
