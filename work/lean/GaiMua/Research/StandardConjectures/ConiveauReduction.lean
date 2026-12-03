import GaiMua.Research.StandardConjectures.HeightWorld

/-!
# The coniveau reduction (M5, S5.1–S5.4 of the optimized plan; sources u8, u9)

* `height_transport` (S5.1) — **the height identity without limits.** Let `Γ : J → W` be the correspondence from the
  degree-0 divisor classes of a curve family. Let `ψ = AJ ∘ Γ : J → M` be surjective onto the Mordell–Weil space of
  the algebraic representative. Suppose `QW (Γ a) = HΘ a` (projection formula for heights, then Faltings–Hriljac on
  the curve) and `HΘ a = Hε (ψ a)` (functoriality of Néron–Tate heights, with `Γ^tΓ = ψ^∨ ε ψ`). If every class of
  `W` is some `Γ a`, then `QW = Hε ∘ AJ`. No injectivity of `AJ` is needed.
* `posDef_of_comp_nondeg` — if `QW = Hε ∘ AJ` with `Hε` positive definite and `QW` nondegenerate, then `QW` is
  positive definite. A class with `AJ x = 0` is in the radical.
* `radical_left_bot`, `radical_right_bot` — a nondegenerate orthogonal sum has nondegenerate summands.
* `sigNeg_lagrangian` (S5.2, G2) — a nondegenerate form with an isotropic subspace of half the dimension has
  `sigNeg = sigPos = half`. This is the trivial lattice `T = V ⊕ H_hor`: vertical classes from smooth fibres are
  isotropic and pair perfectly with the horizontal 1-cycle classes.
* `transfer_neg` (S5.3, u9) — an injective map scaling the form by `λ < 0` into a negative definite space makes the
  form positive definite. This is the discriminant double cover `S̃` with Hodge index.
* `coniveau_A4` (S5.2) and `coniveau_reduction` (S5.4) — the assembled theorems.
-/

namespace GaiMua.Research.StandardConjectures.ConiveauReduction

open QuadraticMap QuadraticForm

/-! ## S5.1: the height transport -/

/-- **The height identity, by transport through a curve family.** -/
theorem height_transport {W M J : Type*} [AddCommGroup W] [Module ℚ W] [AddCommGroup M] [Module ℚ M]
    [AddCommGroup J] [Module ℚ J] (QW : QuadraticForm ℚ W) (Hε : QuadraticForm ℚ M) (AJ : W →ₗ[ℚ] M)
    (Γ : J →ₗ[ℚ] W) (HΘ : J → ℚ) (hrep : ∀ x, ∃ a, Γ a = x) (hproj : ∀ a, QW (Γ a) = HΘ a)
    (hfun : ∀ a, HΘ a = Hε (AJ (Γ a))) : ∀ x, QW x = Hε (AJ x) := by
  intro x
  obtain ⟨a, rfl⟩ := hrep x
  rw [hproj, hfun]

/-- **Semidefinite with isotropic vectors in the radical, and nondegenerate, is definite.** -/
theorem posDef_of_comp_nondeg {W M : Type*} [AddCommGroup W] [Module ℚ W] [AddCommGroup M] [Module ℚ M]
    (QW : QuadraticForm ℚ W) (Hε : QuadraticForm ℚ M) (AJ : W →ₗ[ℚ] M) (hq : ∀ x, QW x = Hε (AJ x))
    (hH : Hε.PosDef) (hnd : QW.radical = ⊥) : QW.PosDef := by
  have hcomp : QW = Hε.comp AJ := by ext x; rw [hq, QuadraticMap.comp_apply]
  intro x hx
  rw [hq]
  by_contra hle
  have h0 : Hε (AJ x) = 0 := by
    by_contra hne
    exact hle (hH (AJ x) (fun h => hne (by rw [h, map_zero])))
  have hAJ : AJ x = 0 := by
    by_contra hne
    exact absurd (hH _ hne) (by rw [h0]; exact lt_irrefl 0)
  apply hx
  have hrad : x ∈ QW.radical := by
    refine ⟨by rw [hq, hAJ, map_zero], ?_⟩
    ext y
    simp only [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply]
    rw [hcomp]
    unfold QuadraticMap.polar
    simp only [QuadraticMap.comp_apply, map_add, hAJ, zero_add, map_zero, sub_zero, sub_self]
  rw [hnd] at hrad
  exact (Submodule.mem_bot ℚ).mp hrad

theorem radical_left_bot {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℚ M₁] [AddCommGroup M₂] [Module ℚ M₂]
    (Q₁ : QuadraticForm ℚ M₁) (Q₂ : QuadraticForm ℚ M₂) (h : (Q₁.prod Q₂).radical = ⊥) : Q₁.radical = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hmem : ((x, 0) : M₁ × M₂) ∈ (Q₁.prod Q₂).radical := by
    refine ⟨by simp [hx.1], LinearMap.ext fun y => ?_⟩
    have := congrArg (fun f => f y.1) hx.2
    simp only [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] at this ⊢
    rw [QuadraticMap.polar_prod]
    simp [this]
  rw [h] at hmem
  have := (Submodule.mem_bot ℚ).mp hmem
  exact congrArg Prod.fst this

theorem radical_right_bot {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℚ M₁] [AddCommGroup M₂] [Module ℚ M₂]
    (Q₁ : QuadraticForm ℚ M₁) (Q₂ : QuadraticForm ℚ M₂) (h : (Q₁.prod Q₂).radical = ⊥) : Q₂.radical = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hmem : ((0, x) : M₁ × M₂) ∈ (Q₁.prod Q₂).radical := by
    refine ⟨by simp [hx.1], LinearMap.ext fun y => ?_⟩
    have := congrArg (fun f => f y.2) hx.2
    simp only [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] at this ⊢
    rw [QuadraticMap.polar_prod]
    simp [this]
  rw [h] at hmem
  have := (Submodule.mem_bot ℚ).mp hmem
  exact congrArg Prod.snd this

theorem radical_bot_of_iso {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℚ M₁] [AddCommGroup M₂] [Module ℚ M₂]
    (Q₁ : QuadraticForm ℚ M₁) (Q₂ : QuadraticForm ℚ M₂) (e : Q₁.IsometryEquiv Q₂) (h : Q₂.radical = ⊥) :
    Q₁.radical = ⊥ := by
  have := QuadraticMap.IsometryEquiv.map_radical e
  rw [h, Submodule.map_eq_bot_iff] at this
  exact this

/-- **Positivity of the height from the polarization locus** (L-3 with Lang–Néron). -/
theorem hpd_of_locus {M S : Type*} [AddCommGroup M] [Module ℚ M] [TopologicalSpace S] [PreconnectedSpace S]
    (Hε : QuadraticForm ℚ M) (U : Set S) (η s₀ : S) (hU : IsClopen U ∧ s₀ ∈ U) (hLN : η ∈ U → Hε.PosDef) :
    Hε.PosDef :=
  hLN (HeightWorld.clopen_all U hU.1 s₀ hU.2 η)

/-! ## S5.2: the trivial lattice -/

/-- **A Lagrangian subspace fixes the signature.** -/
theorem sigNeg_lagrangian {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    (Q : QuadraticForm ℚ M) (hrad : Q.radical = ⊥) (V : Submodule ℚ M) (hV : ∀ v ∈ V, Q v = 0)
    (hdim : 2 * Module.finrank ℚ V = Module.finrank ℚ M) :
    sigNeg Q = Module.finrank ℚ V ∧ sigPos Q = Module.finrank ℚ V := by
  have h1 := sigPos_add_finrank_le_of_nonpos (Q := Q) (V := V) fun v hv => (hV v hv).le
  have h2 := sigPos_add_finrank_le_of_nonpos (Q := -Q) (V := V) fun v hv => by
    simp [hV v hv]
  rw [sigPos_neg] at h2
  have h3 := sigPos_add_sigNeg_add_radical (Q := Q)
  rw [hrad, finrank_bot, add_zero] at h3
  omega

/-! ## S5.3: the discriminant transfer (u9) -/

/-- **Negative scalar transfer into a negative definite space.** -/
theorem transfer_neg {W S : Type*} [AddCommGroup W] [Module ℚ W] [AddCommGroup S] [Module ℚ S]
    (QW : QuadraticForm ℚ W) (QS : QuadraticForm ℚ S) (Φ : W →ₗ[ℚ] S) (hinj : Function.Injective Φ) (lam : ℚ)
    (hlam : lam < 0) (hΦ : ∀ x, QS (Φ x) = lam * QW x) (hneg : (-QS).PosDef) : QW.PosDef := by
  intro x hx
  have h1 : Φ x ≠ 0 := fun h => hx (hinj (h.trans (map_zero Φ).symm))
  have h2 := hneg (Φ x) h1
  change 0 < -(QS (Φ x)) at h2
  rw [hΦ] at h2
  nlinarith

/-! ## The assembled theorems -/

/-- **A4 for a fibred fourfold whose generic fibre has no Griffiths part** (S5.2: G1 + G2). `V ≅ T ⊕ W`, with `T`
the trivial lattice carrying a Lagrangian `L` (vertical classes) of dimension `r`, `W` the algebraically trivial part
with `QW = Hε ∘ AJ`, and `V ≅ N ⊕ P` with `sigNeg N = r`. -/
theorem coniveau_A4 {V T W N P M : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T] [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N] [AddCommGroup P] [Module ℚ P] [FiniteDimensional ℚ P]
    [AddCommGroup M] [Module ℚ M] (QV : QuadraticForm ℚ V) (QT : QuadraticForm ℚ T) (QW : QuadraticForm ℚ W)
    (QN : QuadraticForm ℚ N) (QP : QuadraticForm ℚ P) (Hε : QuadraticForm ℚ M) (AJ : W →ₗ[ℚ] M)
    (L : Submodule ℚ T) (hV : QV.radical = ⊥) (e₁ : (QT.prod QW).IsometryEquiv QV)
    (hL : ∀ v ∈ L, QT v = 0) (hLdim : 2 * Module.finrank ℚ L = Module.finrank ℚ T)
    (hq : ∀ x, QW x = Hε (AJ x)) (hH : Hε.PosDef)
    (hN : sigNeg QN = Module.finrank ℚ L) (hP : QP.radical = ⊥) (e₂ : (QN.prod QP).IsometryEquiv QV) :
    QP.PosDef := by
  have hrad := radical_bot_of_iso _ _ e₁ hV
  have hT := (sigNeg_lagrangian QT (radical_left_bot QT QW hrad) L hL hLdim).1
  have hW := posDef_of_comp_nondeg QW Hε AJ hq hH (radical_right_bot QT QW hrad)
  exact HeightWorld.fibration_A4 QV QT QW QN QP _ hT hW hN hP e₁ e₂

/-- **The coniveau reduction theorem** (S5.4): with the Griffiths core `H` (the orthogonal complement of the trivial
lattice and the algebraically trivial part), A4 holds iff `H` is positive definite. -/
theorem coniveau_reduction {V T W H N P M : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T] [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H] [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N]
    [AddCommGroup P] [Module ℚ P] [FiniteDimensional ℚ P] [AddCommGroup M] [Module ℚ M]
    (QV : QuadraticForm ℚ V) (QT : QuadraticForm ℚ T) (QW : QuadraticForm ℚ W) (QH : QuadraticForm ℚ H)
    (QN : QuadraticForm ℚ N) (QP : QuadraticForm ℚ P) (Hε : QuadraticForm ℚ M) (AJ : W →ₗ[ℚ] M)
    (L : Submodule ℚ T) (hV : QV.radical = ⊥) (e₁ : ((QT.prod QW).prod QH).IsometryEquiv QV)
    (hL : ∀ v ∈ L, QT v = 0) (hLdim : 2 * Module.finrank ℚ L = Module.finrank ℚ T)
    (hq : ∀ x, QW x = Hε (AJ x)) (hH : Hε.PosDef)
    (hN : sigNeg QN = Module.finrank ℚ L) (hP : QP.radical = ⊥) (e₂ : (QN.prod QP).IsometryEquiv QV) :
    QP.PosDef ↔ QH.PosDef := by
  have hrad := radical_bot_of_iso _ _ e₁ hV
  have hTW := radical_left_bot _ _ hrad
  have hT := (sigNeg_lagrangian QT (radical_left_bot QT QW hTW) L hL hLdim).1
  have hW := posDef_of_comp_nondeg QW Hε AJ hq hH (radical_right_bot QT QW hTW)
  exact HeightWorld.reduction_A4 QV QT QW QH QN QP _ hT hW hN hP (radical_right_bot _ _ hrad) e₁ e₂

/-- **A4 through the discriminant double cover** (S5.3, u9): `V ≅ T ⊕ W` with `W` transferred into the primitive
Néron–Severi classes of `S̃` (negative definite by Hodge index) by a negative scalar. -/
theorem discriminant_A4 {V T W N P S : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T] [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N] [AddCommGroup P] [Module ℚ P] [FiniteDimensional ℚ P]
    [AddCommGroup S] [Module ℚ S] (QV : QuadraticForm ℚ V) (QT : QuadraticForm ℚ T) (QW : QuadraticForm ℚ W)
    (QN : QuadraticForm ℚ N) (QP : QuadraticForm ℚ P) (QS : QuadraticForm ℚ S) (Φ : W →ₗ[ℚ] S) (lam : ℚ) (k : ℕ)
    (e₁ : (QT.prod QW).IsometryEquiv QV) (hT : sigNeg QT = k) (hinj : Function.Injective Φ) (hlam : lam < 0)
    (hΦ : ∀ x, QS (Φ x) = lam * QW x) (hneg : (-QS).PosDef) (hN : sigNeg QN = k) (hP : QP.radical = ⊥)
    (e₂ : (QN.prod QP).IsometryEquiv QV) : QP.PosDef :=
  HeightWorld.fibration_A4 QV QT QW QN QP k hT (transfer_neg QW QS Φ hinj lam hlam hΦ hneg) hN hP e₁ e₂

/-! ## Explicit trivial lattices -/

/-- The rank-one form `a x²`. -/
def gram1 (a : ℚ) : QuadraticForm ℚ ℚ := a • QuadraticMap.sq

theorem sigNeg_pos_def {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] (Q : QuadraticForm ℚ M)
    (h : Q.PosDef) : sigNeg Q = 0 := by
  have := Window.sigNeg_le_codim Q ⊤ fun x _ => by
    by_cases h0 : x = 0
    · simp [h0]
    · exact (h x h0).le
  rw [finrank_top] at this
  omega

theorem sigNeg_gram1 (a : ℚ) (ha : 0 < a) : sigNeg (gram1 a) = 0 :=
  sigNeg_pos_def _ fun x hx => by
    simp only [gram1, smul_apply, QuadraticMap.sq_apply, smul_eq_mul]
    exact mul_pos ha (mul_self_pos.mpr hx)

theorem gram2_radical_bot (a b c : ℚ) (hdet : a * c - b * b ≠ 0) : (HeightWorld.gram2 a b c).radical = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hp : ∀ y, QuadraticMap.polar (HeightWorld.gram2 a b c) x y = 0 := by
    intro y
    have := congrArg (fun f => f y) hx.2
    simpa [QuadraticMap.polarBilin_apply_apply] using this
  have e1 := hp (1, 0)
  have e2 := hp (0, 1)
  rw [HeightWorld.gram2_polar] at e1 e2
  simp at e1 e2
  have h1 : a * x.1 + b * x.2 = 0 := by linarith
  have h2 : b * x.1 + c * x.2 = 0 := by linarith
  have hx2 : x.2 = 0 := by
    have : (a * c - b * b) * x.2 = 0 := by linear_combination a * h2 - b * h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hdet
    · exact h
  have hx1 : x.1 = 0 := by
    have : (a * c - b * b) * x.1 = 0 := by linear_combination c * h1 - b * h2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hdet
    · exact h
  exact Prod.ext hx1 hx2

/-- **A hyperbolic plane** `2b xy + c y²`, `b ≠ 0`, has negative index `1`. -/
theorem hyp_sigNeg (b c : ℚ) (hb : b ≠ 0) : sigNeg (HeightWorld.gram2 0 b c) = 1 := by
  have h := sigNeg_lagrangian (HeightWorld.gram2 0 b c)
    (gram2_radical_bot 0 b c (by have := mul_self_pos.mpr hb; linarith)) (LinearMap.range (LinearMap.inl ℚ ℚ ℚ))
    (fun v hv => by obtain ⟨t, rfl⟩ := hv; rw [HeightWorld.gram2_apply]; simp)
    (by rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self, Module.finrank_prod,
      Module.finrank_self])
  rw [h.1, LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]

/-- A positive definite binary form has negative index `0`. -/
theorem sigNeg_gram2_pd (a b c : ℚ) (ha : 0 < a) (hdet : 0 < a * c - b * b) : sigNeg (HeightWorld.gram2 a b c) = 0 :=
  sigNeg_pos_def _ fun x hx => by
    rw [HeightWorld.gram2_apply]
    by_cases h2 : x.2 = 0
    · have h1 : x.1 ≠ 0 := fun h => hx (Prod.ext h h2)
      rw [h2]
      have := mul_self_pos.mpr h1
      nlinarith
    · have := mul_self_pos.mpr h2
      nlinarith [sq_nonneg (a * x.1 + b * x.2)]

/-- The trivial lattice of a bidegree `(d, 2)` hypersurface in `P² × P³` (a quadric surface bundle over `P²`):
`{H₁H₂, H₁², H₂² − (d/2) H₁H₂} ≅ ⟨2⟩ ⊕ [[0, 2], [2, −d²/2]]`, negative index `1 = ρ₁ − 1`. -/
theorem quadbundle_T (d : ℚ) : sigNeg ((gram1 2).prod (HeightWorld.gram2 0 2 (-(d ^ 2) / 2))) = 1 := by
  rw [SigCriterion.sigNeg_prod, sigNeg_gram1 2 (by norm_num), hyp_sigNeg 2 _ (by norm_num)]

/-- The trivial lattice of a cubic fourfold containing a plane: `{h², P}`, Gram `[[3, 1], [1, 3]]`, positive definite,
negative index `0 = ρ₁ − 1`. -/
theorem cubicplane_T : sigNeg (HeightWorld.gram2 3 1 3) = 0 := sigNeg_gram2_pd 3 1 3 (by norm_num) (by norm_num)

/-! ## The zero-C chains for the W3* families (S5.1) -/

/-- **A4 for the bidegree `(a, d)` fibration, every step a theorem.** -/
theorem fibred_A4_E {V W N P M J : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N]
    [AddCommGroup P] [Module ℚ P] [FiniteDimensional ℚ P] [AddCommGroup M] [Module ℚ M] [AddCommGroup J]
    [Module ℚ J] (QV : QuadraticForm ℚ V) (QW : QuadraticForm ℚ W) (QN : QuadraticForm ℚ N) (QP : QuadraticForm ℚ P)
    (Hε : QuadraticForm ℚ M) (AJ : W →ₗ[ℚ] M) (Γ : J →ₗ[ℚ] W) (HΘ : J → ℚ) (a d : ℚ) (hinter : 0 < a ∧ d ≠ 0)
    (horth : Nonempty (((HeightWorld.gram2 a d 0).prod QW).IsometryEquiv QV)) (hV : QV.radical = ⊥)
    (hrep : ∀ x, ∃ t, Γ t = x) (hproj : ∀ t, QW (Γ t) = HΘ t) (hfun : ∀ t, HΘ t = Hε (AJ (Γ t)))
    (hH : Hε.PosDef) (hanc : sigNeg QN = 1 ∧ QP.radical = ⊥ ∧ Nonempty ((QN.prod QP).IsometryEquiv QV)) :
    QP.PosDef := by
  have e₁ := Classical.choice horth
  have hq := height_transport QW Hε AJ Γ HΘ hrep hproj hfun
  have hW := posDef_of_comp_nondeg QW Hε AJ hq hH (radical_right_bot _ _ (radical_bot_of_iso _ _ e₁ hV))
  exact HeightWorld.fibration_A4 QV _ QW QN QP 1 (HeightWorld.bidegree_T a d hinter.1 hinter.2) hW hanc.1 hanc.2.1 e₁
    (Classical.choice hanc.2.2)

/-- **A4 for the pencil fibration, every step a theorem.** -/
theorem pencil_A4_E {V W N P M J N₀ P₀ E : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N]
    [AddCommGroup P] [Module ℚ P] [FiniteDimensional ℚ P] [AddCommGroup M] [Module ℚ M] [AddCommGroup J]
    [Module ℚ J] [AddCommGroup N₀] [Module ℚ N₀] [FiniteDimensional ℚ N₀] [AddCommGroup P₀] [Module ℚ P₀]
    [FiniteDimensional ℚ P₀] [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    (QV : QuadraticForm ℚ V) (QW : QuadraticForm ℚ W) (QN : QuadraticForm ℚ N) (QP : QuadraticForm ℚ P)
    (Hε : QuadraticForm ℚ M) (AJ : W →ₗ[ℚ] M) (Γ : J →ₗ[ℚ] W) (HΘ : J → ℚ) (d : ℚ) (hinter : 0 < d)
    (horth : Nonempty (((HeightWorld.gram2 d 0 (-d)).prod QW).IsometryEquiv QV)) (hV : QV.radical = ⊥)
    (hrep : ∀ x, ∃ t, Γ t = x) (hproj : ∀ t, QW (Γ t) = HΘ t) (hfun : ∀ t, HΘ t = Hε (AJ (Γ t)))
    (hH : Hε.PosDef) (hanc : sigNeg QN = 1 ∧ QP.radical = ⊥ ∧ Nonempty ((QN.prod QP).IsometryEquiv QV))
    (QN₀ : QuadraticForm ℚ N₀) (QP₀ : QuadraticForm ℚ P₀) (QE : QuadraticForm ℚ E)
    (hblow : sigNeg QN₀ = 0 ∧ sigNeg QE = 1 ∧ QP₀.radical = ⊥ ∧
      Nonempty (((QN₀.prod QP₀).prod QE).IsometryEquiv (QN.prod QP))) : QP₀.PosDef := by
  have e₁ := Classical.choice horth
  have hq := height_transport QW Hε AJ Γ HΘ hrep hproj hfun
  have hW := posDef_of_comp_nondeg QW Hε AJ hq hH (radical_right_bot _ _ (radical_bot_of_iso _ _ e₁ hV))
  have hXt := HeightWorld.fibration_A4 QV _ QW QN QP 1 (HeightWorld.pencil_T d hinter) hW hanc.1 hanc.2.1 e₁
    (Classical.choice hanc.2.2)
  exact EndWorldFormal.blowdown_HS QN₀ QP₀ QE QN QP 0 1 hblow.1 hblow.2.1 hanc.1 (Classical.choice hblow.2.2.2)
    hblow.2.2.1 hanc.2.1 hXt

/-- **A4 for quadric surface bundles over `P²`** (bidegree `(d, 2)` in `P² × P³`; u9). -/
theorem quadbundle_A4 {V W N P S : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N]
    [AddCommGroup P] [Module ℚ P] [FiniteDimensional ℚ P] [AddCommGroup S] [Module ℚ S]
    (QV : QuadraticForm ℚ V) (QW : QuadraticForm ℚ W) (QN : QuadraticForm ℚ N) (QP : QuadraticForm ℚ P)
    (QS : QuadraticForm ℚ S) (Φ : W →ₗ[ℚ] S) (lam d : ℚ)
    (hiso : Nonempty ((((gram1 2).prod (HeightWorld.gram2 0 2 (-(d ^ 2) / 2))).prod QW).IsometryEquiv QV))
    (htr : Function.Injective Φ ∧ lam < 0 ∧ ∀ x, QS (Φ x) = lam * QW x) (hneg : (-QS).PosDef)
    (hanc : sigNeg QN = 1 ∧ QP.radical = ⊥ ∧ Nonempty ((QN.prod QP).IsometryEquiv QV)) : QP.PosDef :=
  discriminant_A4 QV _ QW QN QP QS Φ lam 1 (Classical.choice hiso) (quadbundle_T d) htr.1 htr.2.1 htr.2.2 hneg
    hanc.1 hanc.2.1 (Classical.choice hanc.2.2)

/-- **A4 for cubic fourfolds containing a plane, through the discriminant K3** (u9; a second route). -/
theorem cubicplane_A4 {V W N P S : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N]
    [AddCommGroup P] [Module ℚ P] [FiniteDimensional ℚ P] [AddCommGroup S] [Module ℚ S]
    (QV : QuadraticForm ℚ V) (QW : QuadraticForm ℚ W) (QN : QuadraticForm ℚ N) (QP : QuadraticForm ℚ P)
    (QS : QuadraticForm ℚ S) (Φ : W →ₗ[ℚ] S) (lam : ℚ)
    (hiso : Nonempty (((HeightWorld.gram2 3 1 3).prod QW).IsometryEquiv QV))
    (htr : Function.Injective Φ ∧ lam < 0 ∧ ∀ x, QS (Φ x) = lam * QW x) (hneg : (-QS).PosDef)
    (hanc : sigNeg QN = 0 ∧ QP.radical = ⊥ ∧ Nonempty ((QN.prod QP).IsometryEquiv QV)) : QP.PosDef :=
  discriminant_A4 QV _ QW QN QP QS Φ lam 0 (Classical.choice hiso) cubicplane_T htr.1 htr.2.1 htr.2.2 hneg
    hanc.1 hanc.2.1 (Classical.choice hanc.2.2)

/-- **A4 for fourfolds fibred in uniruled threefolds** (G1 + G2): the chain with the height transport. -/
theorem uniruled_A4 {V T W N P M J : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T] [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N] [AddCommGroup P] [Module ℚ P] [FiniteDimensional ℚ P]
    [AddCommGroup M] [Module ℚ M] [AddCommGroup J] [Module ℚ J] (QV : QuadraticForm ℚ V) (QT : QuadraticForm ℚ T)
    (QW : QuadraticForm ℚ W) (QN : QuadraticForm ℚ N) (QP : QuadraticForm ℚ P) (Hε : QuadraticForm ℚ M)
    (AJ : W →ₗ[ℚ] M) (Γ : J →ₗ[ℚ] W) (HΘ : J → ℚ) (L : Submodule ℚ T) (hV : QV.radical = ⊥)
    (hiso : Nonempty ((QT.prod QW).IsometryEquiv QV))
    (hlag : (∀ v ∈ L, QT v = 0) ∧ 2 * Module.finrank ℚ L = Module.finrank ℚ T)
    (hrep : ∀ x, ∃ t, Γ t = x) (hproj : ∀ t, QW (Γ t) = HΘ t) (hfun : ∀ t, HΘ t = Hε (AJ (Γ t)))
    (hH : Hε.PosDef)
    (hanc : sigNeg QN = Module.finrank ℚ L ∧ QP.radical = ⊥ ∧ Nonempty ((QN.prod QP).IsometryEquiv QV)) :
    QP.PosDef :=
  coniveau_A4 QV QT QW QN QP Hε AJ L hV (Classical.choice hiso) hlag.1 hlag.2
    (height_transport QW Hε AJ Γ HΘ hrep hproj hfun) hH hanc.1 hanc.2.1 (Classical.choice hanc.2.2)

/-- **The coniveau reduction for a fibred fourfold** (T3⁻⁺): A4 iff the Griffiths core is positive definite. -/
theorem core_reduction {V T W H N P M J : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T] [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H] [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N]
    [AddCommGroup P] [Module ℚ P] [FiniteDimensional ℚ P] [AddCommGroup M] [Module ℚ M] [AddCommGroup J]
    [Module ℚ J] (QV : QuadraticForm ℚ V) (QT : QuadraticForm ℚ T) (QW : QuadraticForm ℚ W)
    (QH : QuadraticForm ℚ H) (QN : QuadraticForm ℚ N) (QP : QuadraticForm ℚ P) (Hε : QuadraticForm ℚ M)
    (AJ : W →ₗ[ℚ] M) (Γ : J →ₗ[ℚ] W) (HΘ : J → ℚ) (L : Submodule ℚ T) (hV : QV.radical = ⊥)
    (hiso : Nonempty (((QT.prod QW).prod QH).IsometryEquiv QV))
    (hlag : (∀ v ∈ L, QT v = 0) ∧ 2 * Module.finrank ℚ L = Module.finrank ℚ T)
    (hrep : ∀ x, ∃ t, Γ t = x) (hproj : ∀ t, QW (Γ t) = HΘ t) (hfun : ∀ t, HΘ t = Hε (AJ (Γ t)))
    (hH : Hε.PosDef)
    (hanc : sigNeg QN = Module.finrank ℚ L ∧ QP.radical = ⊥ ∧ Nonempty ((QN.prod QP).IsometryEquiv QV)) :
    QP.PosDef ↔ QH.PosDef :=
  coniveau_reduction QV QT QW QH QN QP Hε AJ L hV (Classical.choice hiso) hlag.1 hlag.2
    (height_transport QW Hε AJ Γ HΘ hrep hproj hfun) hH hanc.1 hanc.2.1 (Classical.choice hanc.2.2)

/-- **No-go for the multi-fibration generator (S5.5).** Two fibrations of the same fourfold give two core
reductions `A4 ↔ H₁ PD` and `A4 ↔ H₂ PD`; together they say only `H₁ PD ↔ H₂ PD`, with no sign. -/
theorem cores_equivalent (A H₁ H₂ : Prop) (h₁ : A ↔ H₁) (h₂ : A ↔ H₂) : H₁ ↔ H₂ := h₁.symm.trans h₂

/-- **Nonempty instance (G-NONVACUOUS)** of `sigNeg_lagrangian`: the hyperbolic plane `2xy`, Lagrangian `ℚ × 0`. -/
theorem lagrangian_nonvacuous :
    sigNeg (HeightWorld.gram2 0 1 0) = 1 := by
  have hrad : (HeightWorld.gram2 0 1 0).radical = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hp : ∀ y, QuadraticMap.polar (HeightWorld.gram2 0 1 0) x y = 0 := by
      intro y
      have := congrArg (fun f => f y) hx.2
      simpa [QuadraticMap.polarBilin_apply_apply] using this
    have e1 := hp (1, 0)
    have e2 := hp (0, 1)
    rw [HeightWorld.gram2_polar] at e1 e2
    simp at e1 e2
    exact Prod.ext e2 e1
  have h := sigNeg_lagrangian (HeightWorld.gram2 0 1 0) hrad (LinearMap.range (LinearMap.inl ℚ ℚ ℚ))
    (fun v hv => by
      obtain ⟨a, rfl⟩ := hv
      rw [HeightWorld.gram2_apply]; simp)
    (by rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self, Module.finrank_prod,
      Module.finrank_self])
  rw [h.1, LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]

end GaiMua.Research.StandardConjectures.ConiveauReduction
