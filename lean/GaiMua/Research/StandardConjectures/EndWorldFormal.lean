import GaiMua.Research.StandardConjectures.ProductPieces
import GaiMua.Research.StandardConjectures.SigCriterion
import GaiMua.Research.StandardConjectures.SignedPerm

/-!
# The End-type world: the assembled theorems (M5, P5.6)

All hypotheses below are published inputs (realization, Künneth, Hodge index, Deligne, Katz–Messing, the blow-up
formula, quotients). The reasoning is in the kernel.

* `selfprod_HS` — **the Hodge-type conjecture in codimension 2 for `S × S`**, `S` a surface with `b₁ = 0` and generic
  Frobenius on its transcendental part:
  - the primitive algebraic classes split orthogonally into a Lefschetz–Néron–Severi part (`ProductPieces.lefns_pos`)
    and a `T ⊗ T` part (`EndTypeAlg.endtype_alg_pos`), the latter through the cycle class map into `End(T)`;
  - the `NS ⊗ T` part has no algebraic class.
* `blowup_HS`, `blowdown_HS` — transfer along `Z²(Y) ≅ Z²(X) ⊕ E` (blow-up formula), with `sigNeg E = δ` and
  `ρ₁(Y) = ρ₁(X) + δ`, by `SigCriterion`.
* `quotient_HS` — descent along a finite surjective map (pull-back multiplies the form by the degree).
* `sigNeg_curve_block` — the block of a curve center, the form `−2xy + g y²` on `ℚ²`, has negative index `1`.
-/

namespace GaiMua.Research.StandardConjectures.EndWorldFormal

open Matrix QuadraticMap QuadraticForm

/-- **The Hodge-type conjecture for `S × S`.** -/
theorem selfprod_HS {V : Type*} [AddCommGroup V] [Module ℚ V] (q : LinearMap.BilinForm ℚ V) (Prim : Set V)
    (p0 p2 : V → V) (hdec : ∀ x ∈ Prim, x = p0 x + p2 x) (horth : ∀ x ∈ Prim, q (p0 x) (p2 x) = 0)
    (horth' : ∀ x ∈ Prim, q (p2 x) (p0 x) = 0)
    -- the Lefschetz–Néron–Severi part, in Künneth coordinates
    {ρ₁ ρ₂ : ℕ} (A₁ : Matrix (Fin ρ₁) (Fin ρ₁) ℝ) (A₂ : Matrix (Fin ρ₂) (Fin ρ₂) ℝ) (h₁ : Fin ρ₁ → ℝ)
    (h₂ : Fin ρ₂ → ℝ) (hA₁ : A₁ᵀ = A₁) (hA₂ : A₂ᵀ = A₂) (hd₁ : 0 < h₁ ⬝ᵥ (A₁ *ᵥ h₁))
    (hd₂ : 0 < h₂ ⬝ᵥ (A₂ *ᵥ h₂)) (hneg₁ : ∀ w, w ⬝ᵥ (A₁ *ᵥ h₁) = 0 → w ≠ 0 → w ⬝ᵥ (A₁ *ᵥ w) < 0)
    (hneg₂ : ∀ w, w ⬝ᵥ (A₂ *ᵥ h₂) = 0 → w ≠ 0 → w ⬝ᵥ (A₂ *ᵥ w) < 0)
    (ca cb : V → ℝ) (cM : V → Matrix (Fin ρ₁) (Fin ρ₂) ℝ)
    (hval : ∀ x ∈ Prim, ((q (p0 x) (p0 x) : ℚ) : ℝ) = 2 * ca x * cb x + trace ((cM x)ᵀ * A₁ * cM x * A₂))
    (hprim₁ : ∀ x ∈ Prim, ca x • h₁ + cM x *ᵥ (A₂ *ᵥ h₂) = 0)
    (hprim₂ : ∀ x ∈ Prim, cb x • h₂ + (cM x)ᵀ *ᵥ (A₁ *ᵥ h₁) = 0)
    (hcoord : ∀ x ∈ Prim, p0 x ≠ 0 → ca x ≠ 0 ∨ cb x ≠ 0 ∨ cM x ≠ 0)
    -- the `T ⊗ T` part, through the cycle class map into `End(T)`
    {K : Type*} [Field K] [CharZero K] {r : ℕ} (Q Qi π : Matrix (Fin r) (Fin r) K) (hQ : Qi * Q = 1)
    (hQ' : Q * Qi = 1) (horthπ : πᵀ * Q * π = Q) (Z : Set (Matrix (Fin r) (Fin r) K))
    (ι : V → Matrix (Fin r) (Fin r) K)
    (hι : ∀ x ∈ Prim, ((q (p2 x) (p2 x) : ℚ) : K) = EndTypeAlg.B Q Qi (ι (p2 x)) (ι (p2 x)))
    (hιZ : ∀ x ∈ Prim, ι (p2 x) ∈ Z) (hι0 : ∀ x ∈ Prim, ι (p2 x) = 0 → p2 x = 0)
    (n : ℕ) (hcomm : ∀ φ ∈ Z, φ * π ^ n = π ^ n * φ) (he : ∀ i : Fin r, π ^ (n * i) ∈ Z)
    (hrat : ∀ φ ∈ Z, ∀ ψ ∈ Z, ∃ t : ℚ, EndTypeAlg.B Q Qi φ ψ = (t : K)) (v : Fin r → K)
    (hcyc : Submodule.span K (Set.range fun i : Fin r => ((π ^ n) ^ (i : ℕ)) *ᵥ v) = ⊤) (s : ℕ → ℚ)
    (hs : ∀ k, trace (π ^ k) = (s k : K)) (lam : Fin r → ℂ) (hu : ∀ k, ‖lam k‖ = 1)
    (hsl : ∀ k, (s k : ℂ) = ∑ j, lam j ^ k) (hinj : Function.Injective fun j => lam j ^ n) :
    ∀ x ∈ Prim, x ≠ 0 → 0 < q x x := by
  intro x hx h0
  have hexp : q x x = q (p0 x) (p0 x) + q (p2 x) (p2 x) := by
    conv_lhs => rw [hdec x hx]
    simp only [map_add, LinearMap.add_apply, horth x hx, horth' x hx]
    ring
  have hP0 : 0 ≤ q (p0 x) (p0 x) ∧ (p0 x ≠ 0 → 0 < q (p0 x) (p0 x)) := by
    have key : p0 x ≠ 0 → 0 < q (p0 x) (p0 x) := fun h => by
      have := ProductPieces.lefns_pos A₁ A₂ hA₁ hA₂ h₁ h₂ hd₁ hd₂ hneg₁ hneg₂ (ca x) (cb x) (cM x)
        (hprim₁ x hx) (hprim₂ x hx) (hcoord x hx h)
      rw [← hval x hx] at this
      exact_mod_cast this
    refine ⟨?_, key⟩
    by_cases h : p0 x = 0
    · simp [h]
    · exact (key h).le
  have hP2 : 0 ≤ q (p2 x) (p2 x) ∧ (p2 x ≠ 0 → 0 < q (p2 x) (p2 x)) := by
    have key : p2 x ≠ 0 → 0 < q (p2 x) (p2 x) := fun h => by
      obtain ⟨t, ht, hBt⟩ := EndTypeAlg.endtype_alg_pos Q Qi π hQ hQ' horthπ Z n hcomm he hrat v hcyc s hs lam hu
        hsl hinj (ι (p2 x)) (hιZ x hx) (fun h' => h (hι0 x hx h'))
      have : ((q (p2 x) (p2 x) : ℚ) : K) = (t : K) := by rw [hι x hx, hBt]
      have := Rat.cast_injective this
      rw [this]; exact ht
    refine ⟨?_, key⟩
    by_cases h : p2 x = 0
    · simp [h]
    · exact (key h).le
  rw [hexp]
  by_cases h : p0 x = 0
  · have h2 : p2 x ≠ 0 := by
      intro h2; apply h0; rw [hdec x hx, h, h2, add_zero]
    linarith [hP2.2 h2, hP0.1]
  · linarith [hP0.2 h, hP2.1]

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {M₁ M₂ M₃ M₄ M₅ : Type*} [AddCommGroup M₁] [Module 𝕜 M₁] [FiniteDimensional 𝕜 M₁]
  [AddCommGroup M₂] [Module 𝕜 M₂] [FiniteDimensional 𝕜 M₂] [AddCommGroup M₃] [Module 𝕜 M₃]
  [FiniteDimensional 𝕜 M₃] [AddCommGroup M₄] [Module 𝕜 M₄] [FiniteDimensional 𝕜 M₄]
  [AddCommGroup M₅] [Module 𝕜 M₅] [FiniteDimensional 𝕜 M₅]

/-- **Blow-up.** `Z²(X) = N ⊕ P`, `Z²(Y) = N' ⊕ P'`, and `Z²(Y) ≅ Z²(X) ⊕ E` isometrically. -/
theorem blowup_HS (QN : QuadraticForm 𝕜 M₁) (QP : QuadraticForm 𝕜 M₂) (QE : QuadraticForm 𝕜 M₃)
    (QN' : QuadraticForm 𝕜 M₄) (QP' : QuadraticForm 𝕜 M₅) (k δ : ℕ) (hN : sigNeg QN = k) (hE : sigNeg QE = δ)
    (hN' : sigNeg QN' = k + δ) (e : ((QN.prod QP).prod QE).IsometryEquiv (QN'.prod QP'))
    (hrad : QP.radical = ⊥) (hrad' : QP'.radical = ⊥) (hP : QP.PosDef) : QP'.PosDef := by
  have h1 := (SigCriterion.posDef_iff_sigNeg QN QP k hN hrad).mp hP
  have h2 := (SigCriterion.transfer_sigNeg (QN.prod QP) QE k δ hE).mp h1
  rw [(QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩)] at h2
  exact (SigCriterion.posDef_iff_sigNeg QN' QP' (k + δ) hN' hrad').mpr h2

/-- **Blow-down**: the converse transfer. -/
theorem blowdown_HS (QN : QuadraticForm 𝕜 M₁) (QP : QuadraticForm 𝕜 M₂) (QE : QuadraticForm 𝕜 M₃)
    (QN' : QuadraticForm 𝕜 M₄) (QP' : QuadraticForm 𝕜 M₅) (k δ : ℕ) (hN : sigNeg QN = k) (hE : sigNeg QE = δ)
    (hN' : sigNeg QN' = k + δ) (e : ((QN.prod QP).prod QE).IsometryEquiv (QN'.prod QP'))
    (hrad : QP.radical = ⊥) (hrad' : QP'.radical = ⊥) (hP' : QP'.PosDef) : QP.PosDef := by
  have h1 := (SigCriterion.posDef_iff_sigNeg QN' QP' (k + δ) hN' hrad').mp hP'
  rw [← (QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩)] at h1
  have h2 := (SigCriterion.transfer_sigNeg (QN.prod QP) QE k δ hE).mpr h1
  exact (SigCriterion.posDef_iff_sigNeg QN QP k hN hrad).mpr h2

/-- **Finite quotients.** -/
theorem quotient_HS (QX : QuadraticForm 𝕜 M₁) (QY : QuadraticForm 𝕜 M₂) (f : M₁ →ₗ[𝕜] M₂) (dg : 𝕜) (hdg : 0 < dg)
    (hf : ∀ x, QY (f x) = dg * QX x) (hinj : Function.Injective f) (hY : QY.PosDef) : QX.PosDef := by
  intro x hx
  have h1 := hY (f x) (fun h => hx (hinj (h.trans (map_zero f).symm)))
  rw [hf] at h1
  exact pos_of_mul_pos_right h1 hdg.le

/-- The block of a curve center. -/
def curveBlock (g : 𝕜) : QuadraticForm 𝕜 (𝕜 × 𝕜) :=
  -(2 : 𝕜) • (QuadraticMap.linMulLin (LinearMap.fst 𝕜 𝕜 𝕜) (LinearMap.snd 𝕜 𝕜 𝕜)) +
    g • (QuadraticMap.linMulLin (LinearMap.snd 𝕜 𝕜 𝕜) (LinearMap.snd 𝕜 𝕜 𝕜))

theorem curveBlock_apply (g : 𝕜) (x : 𝕜 × 𝕜) : curveBlock g x = -2 * x.1 * x.2 + g * x.2 * x.2 := by
  simp [curveBlock, QuadraticMap.linMulLin_apply]
  ring

/-- **The curve block has negative index one.** -/
theorem sigNeg_curve_block (g : 𝕜) : sigNeg (curveBlock g) = 1 := by
  apply le_antisymm
  · -- the isotropic line `𝕜 × 0` is positive semidefinite
    have := Window.sigNeg_le_codim (curveBlock g) (LinearMap.range (LinearMap.inl 𝕜 𝕜 𝕜)) fun x hx => by
      obtain ⟨a, rfl⟩ := hx
      rw [curveBlock_apply]; simp
    have hr : Module.finrank 𝕜 (LinearMap.range (LinearMap.inl 𝕜 𝕜 𝕜)) = 1 := by
      rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]
    rw [hr, Module.finrank_prod, Module.finrank_self] at this
    omega
  · -- the line through `(t, 1)`, `t = |g| + 1`, is negative definite
    set t : 𝕜 := |g| + 1 with ht
    set w : 𝕜 × 𝕜 := (t, 1) with hw
    have hw0 : w ≠ 0 := by intro h; have := congrArg Prod.snd h; simp [hw] at this
    have hneg : curveBlock g w < 0 := by
      rw [curveBlock_apply, hw]
      have : g ≤ |g| := le_abs_self g
      have : 0 ≤ |g| := abs_nonneg g
      simp only [mul_one]
      nlinarith
    have hdef : ((-(curveBlock g)).restrict (𝕜 ∙ w)).PosDef := by
      rintro ⟨y, hy⟩ hy0
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have hc : c ≠ 0 := by rintro rfl; exact hy0 (by simp)
      simp only [restrict_apply, QuadraticMap.neg_apply, QuadraticMap.map_smul, smul_eq_mul]
      have h1 : 0 < c * c := mul_self_pos.mpr hc
      have h2 := mul_pos h1 (neg_pos.mpr hneg)
      linarith
    have := le_sigNeg_of_negDef (curveBlock g) hdef
    rwa [finrank_span_singleton hw0] at this

/-- **Numerical Lefschetz decomposition in codimension 2 of a fourfold** (no standard conjecture needed).
`V₁, V₂, V₃` are the numerical classes of codimension 1, 2, 3, `L` the cup product with the ample class, `p` the
perfect pairing `Z¹ × Z³ → ℚ`, `q` the pairing on `Z²`, `hproj` the projection formula and `hB` the nondegeneracy of
`D · D' · L²` (Hodge index for divisors). Then `Z² = L·Z¹ ⊕ ker(L)`, orthogonally; `ker(L) = Z²_prim`. -/
theorem numerical_lefschetz2 {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℚ V₁] [FiniteDimensional ℚ V₁]
    [AddCommGroup V₂] [Module ℚ V₂] [AddCommGroup V₃] [Module ℚ V₃] [FiniteDimensional ℚ V₃]
    (L₁₂ : V₁ →ₗ[ℚ] V₂) (L₂₃ : V₂ →ₗ[ℚ] V₃) (p : V₁ →ₗ[ℚ] V₃ →ₗ[ℚ] ℚ) (q : LinearMap.BilinForm ℚ V₂)
    (hp₁ : ∀ a, (∀ c, p a c = 0) → a = 0) (hp₃ : ∀ c, (∀ a, p a c = 0) → c = 0)
    (hproj : ∀ a y, q (L₁₂ a) y = p a (L₂₃ y)) (hB : ∀ a, (∀ a', p a' (L₂₃ (L₁₂ a)) = 0) → a = 0) :
    IsCompl (LinearMap.range L₁₂) (LinearMap.ker L₂₃) ∧ ∀ a, ∀ y ∈ LinearMap.ker L₂₃, q (L₁₂ a) y = 0 := by
  have horth : ∀ a, ∀ y ∈ LinearMap.ker L₂₃, q (L₁₂ a) y = 0 := by
    intro a y hy
    rw [hproj, LinearMap.mem_ker.mp hy, map_zero]
  have hinj : Function.Injective (L₂₃ ∘ₗ L₁₂) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    exact hB a fun a' => by rw [show L₂₃ (L₁₂ a) = 0 from ha, map_zero]
  have hdim : Module.finrank ℚ V₃ ≤ Module.finrank ℚ V₁ := by
    have hi : Function.Injective p.flip := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      exact hp₃ c fun a => by
        have := congrArg (fun f => f a) hc
        simpa using this
    have := LinearMap.finrank_le_finrank_of_injective hi
    rwa [Subspace.dual_finrank_eq] at this
  have hsurj : Function.Surjective (L₂₃ ∘ₗ L₁₂) := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm this hdim)).mp hinj
  refine ⟨⟨?_, ?_⟩, horth⟩
  · rw [Submodule.disjoint_def]
    rintro y ⟨a, rfl⟩ hy
    have : a = 0 := hinj (by simpa using hy)
    simp [this]
  · rw [codisjoint_iff, eq_top_iff]
    intro y _
    obtain ⟨a, ha⟩ := hsurj (L₂₃ y)
    have hmem : y - L₁₂ a ∈ LinearMap.ker L₂₃ := by
      rw [LinearMap.mem_ker, map_sub, show L₂₃ (L₁₂ a) = L₂₃ y from ha, sub_self]
    have : y = L₁₂ a + (y - L₁₂ a) := by abel
    rw [this]
    exact Submodule.add_mem_sup ⟨a, rfl⟩ hmem

/-- The bilinear statement as positivity of the quadratic form of the primitive classes. -/
theorem posDef_of_prim {V : Type*} [AddCommGroup V] [Module ℚ V] (q : LinearMap.BilinForm ℚ V)
    (QP : QuadraticForm ℚ V) (Prim : Set V) (hQ : ∀ x, QP x = q x x) (hPrim : Prim = Set.univ)
    (h : ∀ x ∈ Prim, x ≠ 0 → 0 < q x x) : QP.PosDef := by
  intro x hx
  rw [hQ]
  exact h x (hPrim ▸ Set.mem_univ x) hx

/-- **Nonempty instance (G-NONVACUOUS)** of the End-type theorem: `r = 1`, `π = 1`, `Q = 1`, the class `1`. -/
theorem endtype_nonvacuous : ∃ t : ℚ, 0 < t ∧
    EndTypeAlg.B (1 : Matrix (Fin 1) (Fin 1) ℚ) 1 1 1 = (t : ℚ) :=
  EndTypeAlg.endtype_alg_pos (K := ℚ) 1 1 1 (by simp) (by simp) (by simp) {φ | ∃ a : ℚ, φ = a • 1} 1
    (fun φ _ => by simp) (fun i => ⟨1, by simp⟩)
    (fun φ hφ ψ hψ => ⟨EndTypeAlg.B 1 1 φ ψ, by simp⟩) (fun _ => 1)
    (by
      rw [eq_top_iff]
      intro x _
      have : x = x 0 • (fun _ => (1 : ℚ)) := by funext i; fin_cases i; simp
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩))
    (fun _ => 1) (fun k => by simp) (fun _ => 1) (fun _ => by simp) (fun k => by simp)
    (fun a b _ => Subsingleton.elim a b) 1 ⟨1, by simp⟩ (by decide)

end GaiMua.Research.StandardConjectures.EndWorldFormal
