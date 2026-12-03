import GaiMua.Research.StandardConjectures.SigCriterion

/-!
# Hodge index as a signature statement (M5, P5.7)

* `sigPos_eq_one` — if `Q(h) > 0` and `Q` is negative definite on the `Q`-orthogonal of `h`, then `sigPos Q = 1`.
  This is the Hodge index theorem for a surface (`NS(S)`), and for divisors on a fourfold (`D ↦ D²L²`), read
  through Sylvester's law.
* `sigNeg_neg_eq_one` — so `sigNeg(−Q) = 1`. The blow-up summand `NS(Z)` with the form `−Q_Z` has negative index `1`.
* `sigNeg_eq_pred` — `sigNeg Q = dim − 1` for such a nondegenerate `Q`. This is the negative index `ρ₁ − 1` of `L·Z¹`.
-/

namespace GaiMua.Research.StandardConjectures.HodgeIndexSig

open QuadraticMap QuadraticForm

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {M : Type*} [AddCommGroup M] [Module 𝕜 M] [FiniteDimensional 𝕜 M]

/-- **Hodge index ⇒ `sigPos = 1`.** -/
theorem sigPos_eq_one (Q : QuadraticForm 𝕜 M) (h : M) (hh : 0 < Q h)
    (hneg : ∀ w, QuadraticMap.polar Q h w = 0 → w ≠ 0 → Q w < 0) : sigPos Q = 1 := by
  have hh0 : h ≠ 0 := by rintro rfl; simp at hh
  apply le_antisymm
  · set φ : M →ₗ[𝕜] 𝕜 := QuadraticMap.polarBilin Q h with hφ
    have hle := sigPos_add_finrank_le_of_nonpos (Q := Q) (V := LinearMap.ker φ) fun w hw => by
      by_cases h0 : w = 0
      · simp [h0]
      · exact (hneg w (by simpa [hφ] using hw) h0).le
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hr : Module.finrank 𝕜 (LinearMap.range φ) ≤ 1 := by
      calc Module.finrank 𝕜 (LinearMap.range φ) ≤ Module.finrank 𝕜 𝕜 := Submodule.finrank_le _
        _ = 1 := Module.finrank_self 𝕜
    omega
  · have hdef : (Q.restrict (𝕜 ∙ h)).PosDef := by
      rintro ⟨y, hy⟩ hy0
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have hc : c ≠ 0 := by rintro rfl; exact hy0 (by simp)
      simp only [restrict_apply, QuadraticMap.map_smul, smul_eq_mul]
      exact mul_pos (mul_self_pos.mpr hc) hh
    have := le_sigPos_of_posDef Q hdef
    rwa [finrank_span_singleton hh0] at this

/-- The blow-up summand: `sigNeg(−Q) = 1`. -/
theorem sigNeg_neg_eq_one (Q : QuadraticForm 𝕜 M) (h : M) (hh : 0 < Q h)
    (hneg : ∀ w, QuadraticMap.polar Q h w = 0 → w ≠ 0 → Q w < 0) : sigNeg (-Q) = 1 := by
  rw [sigNeg_neg]
  exact sigPos_eq_one Q h hh hneg

/-- The Lefschetz part: `sigNeg Q = dim − 1`. -/
theorem sigNeg_eq_pred (Q : QuadraticForm 𝕜 M) (h : M) (hh : 0 < Q h)
    (hneg : ∀ w, QuadraticMap.polar Q h w = 0 → w ≠ 0 → Q w < 0) (hrad : Q.radical = ⊥) :
    sigNeg Q = Module.finrank 𝕜 M - 1 := by
  have h1 := sigPos_eq_one Q h hh hneg
  have h2 := sigPos_add_sigNeg_add_radical (Q := Q)
  rw [h1, hrad, finrank_bot, add_zero] at h2
  omega

end GaiMua.Research.StandardConjectures.HodgeIndexSig
