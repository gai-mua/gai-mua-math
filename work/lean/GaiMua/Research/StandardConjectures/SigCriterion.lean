import GaiMua.Research.StandardConjectures.Window
import Mathlib.LinearAlgebra.QuadraticForm.Prod

/-!
# Signatures of orthogonal sums and the transfer of the Hodge-type conjecture (M5, P5.6)

* `sigNeg_prod` — **Sylvester for orthogonal sums**: `sigNeg (Q₁ ⊕ Q₂) = sigNeg Q₁ + sigNeg Q₂`.
* `posDef_iff_sigNeg` — for a fourfold `X`, split the numerical classes as `Z²_num = L·Z¹ ⊕ Z²_prim`. This is
  orthogonal, and `L·Z¹` has negative index `ρ₁ − 1` by Hodge index for divisors. If the whole form is nondegenerate,
  **the Hodge-type conjecture (positivity on `Z²_prim`) is equivalent to `sigNeg Z²_num = ρ₁ − 1`**. The right side
  does not mention `L`.
* `transfer_sigNeg` — if `Z²(Y) ≅ Z²(X) ⊕ E` isometrically with `sigNeg E = δ`, the signature condition moves
  between `X` and `Y`, with `ρ₁` shifted by `δ`. This is the blow-up step:
  - a center that is a surface `Z` gives `E = NS(Z)` with the form `−Q_Z`, so `δ = 1` by Hodge index on `Z`;
  - a center that is a curve gives the hyperbolic plane spanned by the fibre and `j_*ξ`, so `δ = 1`.
-/

namespace GaiMua.Research.StandardConjectures.SigCriterion

open QuadraticMap QuadraticForm

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {M₁ M₂ : Type*} [AddCommGroup M₁] [Module 𝕜 M₁] [FiniteDimensional 𝕜 M₁]
  [AddCommGroup M₂] [Module 𝕜 M₂] [FiniteDimensional 𝕜 M₂]

/-- The product of two submodules is the product of the modules. -/
def prodSubEquiv (A : Submodule 𝕜 M₁) (B : Submodule 𝕜 M₂) : (A.prod B) ≃ₗ[𝕜] A × B where
  toFun x := (⟨x.1.1, (Submodule.mem_prod.mp x.2).1⟩, ⟨x.1.2, (Submodule.mem_prod.mp x.2).2⟩)
  invFun y := ⟨(y.1.1, y.2.1), Submodule.mem_prod.mpr ⟨y.1.2, y.2.2⟩⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  left_inv := by intro x; rfl
  right_inv := by intro y; rfl

theorem finrank_subprod (A : Submodule 𝕜 M₁) (B : Submodule 𝕜 M₂) :
    Module.finrank 𝕜 (A.prod B) = Module.finrank 𝕜 A + Module.finrank 𝕜 B := by
  rw [(prodSubEquiv A B).finrank_eq, Module.finrank_prod]

/-- A positive semidefinite subspace of dimension `dim − sigNeg`. -/
theorem exists_psd (Q : QuadraticForm 𝕜 M₁) :
    ∃ W : Submodule 𝕜 M₁, Module.finrank 𝕜 W + sigNeg Q = Module.finrank 𝕜 M₁ ∧ ∀ x ∈ W, 0 ≤ Q x := by
  obtain ⟨V, hV, hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
  have hdisj : Disjoint V Q.radical := by
    rw [Submodule.disjoint_def]
    intro x hxV hxR
    by_contra hx
    have := hpos ⟨x, hxV⟩ (by simpa using hx)
    rw [restrict_apply] at this
    exact (lt_irrefl _ (hxR.1 ▸ this))
  refine ⟨V ⊔ Q.radical, ?_, ?_⟩
  · have h1 := Submodule.finrank_sup_add_finrank_inf_eq V Q.radical
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at h1
    have h2 := sigPos_add_sigNeg_add_radical (Q := Q)
    omega
  · intro x hx
    obtain ⟨a, ha, r, hr, rfl⟩ := Submodule.mem_sup.mp hx
    have hpr : QuadraticMap.polar Q a r = 0 := by
      have := congrArg (fun f => f a) hr.2
      simp only [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] at this
      rw [QuadraticMap.polar_comm]
      exact this
    have hQ : Q (a + r) = Q a := by
      unfold QuadraticMap.polar at hpr
      rw [hr.1] at hpr
      linarith
    rw [hQ]
    by_cases ha0 : a = 0
    · simp [ha0]
    · exact (hpos ⟨a, ha⟩ (by simpa using ha0)).le

/-- **Sylvester for orthogonal sums.** -/
theorem sigNeg_prod (Q₁ : QuadraticForm 𝕜 M₁) (Q₂ : QuadraticForm 𝕜 M₂) :
    sigNeg (Q₁.prod Q₂) = sigNeg Q₁ + sigNeg Q₂ := by
  apply le_antisymm
  · obtain ⟨W₁, hW₁, hp₁⟩ := exists_psd Q₁
    obtain ⟨W₂, hW₂, hp₂⟩ := exists_psd Q₂
    have hle := Window.sigNeg_le_codim (Q₁.prod Q₂) (W₁.prod W₂) fun x hx => by
      rw [QuadraticMap.prod_apply]
      exact add_nonneg (hp₁ _ (Submodule.mem_prod.mp hx).1) (hp₂ _ (Submodule.mem_prod.mp hx).2)
    rw [finrank_subprod, Module.finrank_prod] at hle
    omega
  · obtain ⟨A, hA, hnA⟩ := exists_finrank_eq_sigNeg_and_negDef Q₁
    obtain ⟨B, hB, hnB⟩ := exists_finrank_eq_sigNeg_and_negDef Q₂
    have : ((-(Q₁.prod Q₂)).restrict (A.prod B)).PosDef := by
      rintro ⟨⟨a, b⟩, hab⟩ h0
      obtain ⟨ha, hb⟩ := Submodule.mem_prod.mp hab
      simp only [restrict_apply, QuadraticMap.neg_apply, QuadraticMap.prod_apply, neg_add]
      have h1 : 0 ≤ -Q₁ a := by
        by_cases h : a = 0
        · simp [h]
        · have := hnA ⟨a, ha⟩ (by simpa using h); simpa using this.le
      have h2 : 0 ≤ -Q₂ b := by
        by_cases h : b = 0
        · simp [h]
        · have := hnB ⟨b, hb⟩ (by simpa using h); simpa using this.le
      by_cases h : a = 0
      · have hb0 : b ≠ 0 := by
          intro hb0
          apply h0
          ext <;> simp [h, hb0]
        have := hnB ⟨b, hb⟩ (by simpa using hb0)
        simp only [restrict_apply, QuadraticMap.neg_apply] at this
        linarith
      · have := hnA ⟨a, ha⟩ (by simpa using h)
        simp only [restrict_apply, QuadraticMap.neg_apply] at this
        linarith
    have := le_sigNeg_of_negDef (Q₁.prod Q₂) this
    rw [finrank_subprod, hA, hB] at this
    exact this

/-- **The criterion.** With `Z² = N ⊕ P` orthogonal (`N = L·Z¹`, `P = Z²_prim`), nondegenerate, and
`sigNeg N = k`: positivity on `P` is equivalent to `sigNeg Z² = k`. -/
theorem posDef_iff_sigNeg (QN : QuadraticForm 𝕜 M₁) (QP : QuadraticForm 𝕜 M₂) (k : ℕ) (hN : sigNeg QN = k)
    (hrad : QP.radical = ⊥) : QP.PosDef ↔ sigNeg (QN.prod QP) = k := by
  rw [sigNeg_prod, hN]
  constructor
  · intro hP
    have : sigNeg QP = 0 := by
      have := Window.sigNeg_le_codim QP ⊤ fun x _ => by
        by_cases h : x = 0
        · simp [h]
        · exact (hP x h).le
      rw [finrank_top] at this
      omega
    omega
  · intro h
    have hneg : sigNeg QP = 0 := by omega
    have hsum := sigPos_add_sigNeg_add_radical (Q := QP)
    rw [hneg, hrad, finrank_bot, add_zero, add_zero] at hsum
    obtain ⟨V, hV, hpos⟩ := exists_finrank_eq_sigPos_and_posDef QP
    have htop : V = ⊤ := Submodule.eq_top_of_finrank_eq (hV.trans hsum)
    intro x hx
    have := hpos ⟨x, htop ▸ Submodule.mem_top⟩ (fun h => hx (congrArg Subtype.val h))
    simpa using this

/-- **Transfer along an isometric orthogonal summand** (the blow-up step). -/
theorem transfer_sigNeg (Q : QuadraticForm 𝕜 M₁) (QE : QuadraticForm 𝕜 M₂) (k δ : ℕ) (hE : sigNeg QE = δ) :
    sigNeg Q = k ↔ sigNeg (Q.prod QE) = k + δ := by
  rw [sigNeg_prod, hE]
  omega

end GaiMua.Research.StandardConjectures.SigCriterion
