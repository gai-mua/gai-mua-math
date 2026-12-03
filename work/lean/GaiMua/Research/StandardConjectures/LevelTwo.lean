import GaiMua.Research.StandardConjectures.ConiveauReduction

/-!
# Level ≤ 2 (M5, plan v7 V1–V5)

* `blowup_surface_A4` (V1) — the blow-up `X = Bl_S Y` of a fourfold `Y` satisfying A4 along a smooth surface `S`
  satisfies A4. The summand `NS(S)` comes with the form `−Q_S`, of negative index 1 by Hodge index on `S`. This covers
  the degree-1-in-`t` hypersurfaces of `P¹ × M`.
* `pd_of_semidef_nondeg` — a positive semidefinite nondegenerate form is positive definite.
* `square_trick` (E15) — a nondegenerate form that is semidefinite of one sign and takes one positive value is
  positive definite.
* `core_to_abelian` (E15, the minimal condition) — a positive similitude `Φ : H ↪ A` of the hard core into a space
  where the form is positive definite (the primitive algebraic classes of an abelian variety, positive by Milne 2002
  Thm 3.3 from the Hodge conjecture for CM abelian varieties, L-ext) makes the core positive.
* `level_two_A4` (V4) — **the level ≤ 2 classification**. If `Z²_num ≅ T ⊕ Σ_i W_i` orthogonally, with `T` of
  negative index `ρ₁ − 1` and every `W_i` positive definite (each by its own mechanism: heights, discriminant cover,
  cylinder scalar, blow-up), then A4 holds.
* `level_two_core` — with a hard core `H`, A4 ⇔ `H` positive definite.
-/

namespace GaiMua.Research.StandardConjectures.LevelTwo

open QuadraticMap QuadraticForm

/-- **Blow-up of a fourfold satisfying A4 along a surface.** -/
theorem blowup_surface_A4 {N P E N' P' : Type*} [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N]
    [AddCommGroup P] [Module ℚ P] [FiniteDimensional ℚ P] [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    [AddCommGroup N'] [Module ℚ N'] [FiniteDimensional ℚ N'] [AddCommGroup P'] [Module ℚ P']
    [FiniteDimensional ℚ P'] (QN : QuadraticForm ℚ N) (QP : QuadraticForm ℚ P) (QS : QuadraticForm ℚ E)
    (QN' : QuadraticForm ℚ N') (QP' : QuadraticForm ℚ P') (k : ℕ) (hN : sigNeg QN = k) (hN' : sigNeg QN' = k + 1)
    (h : E) (hh : 0 < QS h) (hneg : ∀ w, QuadraticMap.polar QS h w = 0 → w ≠ 0 → QS w < 0)
    (e : ((QN.prod QP).prod (-QS)).IsometryEquiv (QN'.prod QP')) (hrad : QP.radical = ⊥)
    (hrad' : QP'.radical = ⊥) (hP : QP.PosDef) : QP'.PosDef :=
  EndWorldFormal.blowup_HS QN QP (-QS) QN' QP' k 1 hN (HodgeIndexSig.sigNeg_neg_eq_one QS h hh hneg) hN' e hrad hrad'
    hP

/-- **A positive semidefinite nondegenerate form is positive definite.** -/
theorem pd_of_semidef_nondeg {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    (Q : QuadraticForm ℚ M) (hrad : Q.radical = ⊥) (hsd : ∀ x, 0 ≤ Q x) : Q.PosDef := by
  have hneg : sigNeg Q = 0 := by
    have := Window.sigNeg_le_codim Q ⊤ fun x _ => hsd x
    rw [finrank_top] at this
    omega
  have hsum := sigPos_add_sigNeg_add_radical (Q := Q)
  rw [hneg, hrad, finrank_bot, add_zero, add_zero] at hsum
  obtain ⟨V, hV, hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
  have htop : V = ⊤ := Submodule.eq_top_of_finrank_eq (hV.trans hsum)
  intro x hx
  have := hpos ⟨x, htop ▸ Submodule.mem_top⟩ (fun h => hx (congrArg Subtype.val h))
  simpa using this

/-- **The square trick.** Semidefinite of one sign, nondegenerate, one positive value ⇒ positive definite. -/
theorem square_trick {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] (Q : QuadraticForm ℚ M)
    (hrad : Q.radical = ⊥) (hsign : (∀ x, 0 ≤ Q x) ∨ (∀ x, Q x ≤ 0)) (v : M) (hv : 0 < Q v) : Q.PosDef := by
  rcases hsign with h | h
  · exact pd_of_semidef_nondeg Q hrad h
  · exact absurd (h v) (not_le.mpr hv)

/-- **The minimal condition: the hard core embedded in an abelian motive.** -/
theorem core_to_abelian {H A : Type*} [AddCommGroup H] [Module ℚ H] [AddCommGroup A] [Module ℚ A]
    (QH : QuadraticForm ℚ H) (QA : QuadraticForm ℚ A) (Φ : H →ₗ[ℚ] A) (c : ℚ) (hc : 0 < c)
    (hΦ : ∀ x, QA (Φ x) = c * QH x) (hinj : Function.Injective Φ) (hA : QA.PosDef) : QH.PosDef := by
  intro x hx
  have h1 := hA (Φ x) (fun h => hx (hinj (h.trans (map_zero Φ).symm)))
  rw [hΦ] at h1
  exact pos_of_mul_pos_right h1 hc.le

/-- A finite orthogonal sum of positive definite forms (two summands; iterate). -/
theorem prod_posDef {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℚ M₁] [AddCommGroup M₂] [Module ℚ M₂]
    (Q₁ : QuadraticForm ℚ M₁) (Q₂ : QuadraticForm ℚ M₂) (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) : (Q₁.prod Q₂).PosDef := by
  rintro ⟨a, b⟩ hab
  simp only [QuadraticMap.prod_apply]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => hab (by simp [ha, hb])
    rw [ha, map_zero, zero_add]
    exact h₂ b hb
  · by_cases hb : b = 0
    · rw [hb, map_zero, add_zero]
      exact h₁ a ha
    · exact add_pos (h₁ a ha) (h₂ b hb)

/-- **The level ≤ 2 classification.** `Z² ≅ T ⊕ (W₁ ⊕ W₂)`: two positive mechanisms (e.g. the Néron–Tate part and the
discriminant-cover part, or the cylinder part and an exceptional part). -/
theorem level_two_A4 {V T W₁ W₂ N P : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T] [AddCommGroup W₁] [Module ℚ W₁] [FiniteDimensional ℚ W₁]
    [AddCommGroup W₂] [Module ℚ W₂] [FiniteDimensional ℚ W₂] [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N]
    [AddCommGroup P] [Module ℚ P] [FiniteDimensional ℚ P] (QV : QuadraticForm ℚ V) (QT : QuadraticForm ℚ T)
    (Q₁ : QuadraticForm ℚ W₁) (Q₂ : QuadraticForm ℚ W₂) (QN : QuadraticForm ℚ N) (QP : QuadraticForm ℚ P) (k : ℕ)
    (hT : sigNeg QT = k) (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) (hN : sigNeg QN = k) (hP : QP.radical = ⊥)
    (e₁ : (QT.prod (Q₁.prod Q₂)).IsometryEquiv QV) (e₂ : (QN.prod QP).IsometryEquiv QV) : QP.PosDef :=
  HeightWorld.fibration_A4 QV QT (Q₁.prod Q₂) QN QP k hT (prod_posDef Q₁ Q₂ h₁ h₂) hN hP e₁ e₂

/-- **Level ≤ 2 with a hard core.** -/
theorem level_two_core {V T W₁ W₂ H N P : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T] [AddCommGroup W₁] [Module ℚ W₁] [FiniteDimensional ℚ W₁]
    [AddCommGroup W₂] [Module ℚ W₂] [FiniteDimensional ℚ W₂] [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N] [AddCommGroup P] [Module ℚ P] [FiniteDimensional ℚ P]
    (QV : QuadraticForm ℚ V) (QT : QuadraticForm ℚ T) (Q₁ : QuadraticForm ℚ W₁) (Q₂ : QuadraticForm ℚ W₂)
    (QH : QuadraticForm ℚ H) (QN : QuadraticForm ℚ N) (QP : QuadraticForm ℚ P) (k : ℕ) (hT : sigNeg QT = k)
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) (hN : sigNeg QN = k) (hP : QP.radical = ⊥) (hH : QH.radical = ⊥)
    (e₁ : ((QT.prod (Q₁.prod Q₂)).prod QH).IsometryEquiv QV) (e₂ : (QN.prod QP).IsometryEquiv QV) :
    QP.PosDef ↔ QH.PosDef :=
  HeightWorld.reduction_A4 QV QT (Q₁.prod Q₂) QH QN QP k hT (prod_posDef Q₁ Q₂ h₁ h₂) hN hP hH e₁ e₂

/-- **Full specialization (u3-full).** If every primitive class of `X_p` is the specialization of a primitive class
of the lift (`sp` surjective, preserving the form), and the form on the lift is positive definite (Hodge–Riemann on
`H^{2,2}_prim` when `h^{4,0} = h^{3,1} = 0`), then `X_p` satisfies A4. -/
theorem specialization_full_A4 {Wη Wp : Type*} [AddCommGroup Wη] [Module ℚ Wη] [AddCommGroup Wp] [Module ℚ Wp]
    (Qη : QuadraticForm ℚ Wη) (Qp : QuadraticForm ℚ Wp) (sp : Wη →ₗ[ℚ] Wp) (hsurj : Function.Surjective sp)
    (hform : ∀ x, Qp (sp x) = Qη x) (hη : Qη.PosDef) : Qp.PosDef := by
  intro y hy
  obtain ⟨x, rfl⟩ := hsurj y
  rw [hform]
  exact hη x (fun h => hy (by rw [h, map_zero]))

/-- **The pullback pencil.** `π : X → P^m` with uniruled fibres; `X̃ = Bl_Z X` (`Z = π⁻¹` of the base locus, a smooth
surface) is fibred over `P¹` in the uniruled threefolds `π⁻¹(H_t)`. A4 for `X̃` (by `ConiveauReduction.uniruled_A4`)
descends to `X` by blowing down (`EndWorldFormal.blowdown_HS`; the summand `NS(Z)` with `−Q_Z`, negative index 1). -/
theorem pullback_pencil_A4 {N P E N' P' : Type*} [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N]
    [AddCommGroup P] [Module ℚ P] [FiniteDimensional ℚ P] [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    [AddCommGroup N'] [Module ℚ N'] [FiniteDimensional ℚ N'] [AddCommGroup P'] [Module ℚ P']
    [FiniteDimensional ℚ P'] (QN : QuadraticForm ℚ N) (QP : QuadraticForm ℚ P) (QZ : QuadraticForm ℚ E)
    (QN' : QuadraticForm ℚ N') (QP' : QuadraticForm ℚ P') (k : ℕ) (hN : sigNeg QN = k) (hN' : sigNeg QN' = k + 1)
    (h : E) (hh : 0 < QZ h) (hneg : ∀ w, QuadraticMap.polar QZ h w = 0 → w ≠ 0 → QZ w < 0)
    (e : ((QN.prod QP).prod (-QZ)).IsometryEquiv (QN'.prod QP')) (hrad : QP.radical = ⊥)
    (hrad' : QP'.radical = ⊥) (hXt : QP'.PosDef) : QP.PosDef :=
  EndWorldFormal.blowdown_HS QN QP (-QZ) QN' QP' k 1 hN (HodgeIndexSig.sigNeg_neg_eq_one QZ h hh hneg) hN' e hrad
    hrad' hXt

/-- **Nonempty instance (G-NONVACUOUS)** of `prod_posDef` and `square_trick`: `x²` on `ℚ`. -/
theorem level_nonvacuous : (QuadraticMap.sq : QuadraticForm ℚ ℚ).PosDef := by
  intro x hx
  simp only [QuadraticMap.sq_apply]
  exact mul_self_pos.mpr hx

end GaiMua.Research.StandardConjectures.LevelTwo
