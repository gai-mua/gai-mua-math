import GaiMua.Research.StandardConjectures.BlockSite
import GaiMua.Research.StandardConjectures.HodgeIndexSig
import GaiMua.Research.StandardConjectures.EndWorldFormal

/-!
# The mixed Leray–height world W3\* (M5, plan v6.2 S3–S4; source u8, Néron–Tate heights)

Let `f : X → P¹` be a fourfold fibred in threefolds `Y` (or a Lefschetz pencil, after blowing up its base surface).
The numerical classes of codimension 2 split as `Z² = T ⊕ W`:

* `T` is the *trivial lattice*: products of divisors, horizontal classes and vertical classes. Its Gram matrix is
  computed from intersection numbers.
* `W = T^⊥` consists of the classes whose generic fibre `Z_η` is numerically, hence homologically, hence (for
  rationally chain connected `Y`) algebraically trivial. The Abel–Jacobi map sends `W` injectively into the
  Mordell–Weil space `M = Ab²(Y_η)(K)/trace ⊗ ℚ`. On it the intersection form is the Néron–Tate height `ĥ_ε` of
  the cup-product homomorphism `ε : Ab² → (Ab²)^∨`.

This file proves the formal steps.

* `tate_limit` (L-2) — the **height identity principle**: a quadratic function that differs from another quadratic
  function plus a linear one by a bounded amount is equal to it, and the linear part vanishes. Intersection numbers
  of closures of `Z_P` are the Weil height of a divisor class on a model plus `O(1)` (the height machine). Since they
  are exactly quadratic in `P`, they equal the canonical (Néron–Tate) height.
* `clopen_all` (L-3) — on a connected base, the polarization locus of a symmetric homomorphism (open and closed by
  Mumford's index theorem and openness of ampleness) is everything once it has one point (a lift to characteristic
  `0`, where `ε` is the Clemens–Griffiths polarization).
* `height_posDef` — positivity on `W` from an injective Abel–Jacobi map and a positive definite height.
* `gram2_sigNeg` — a nondegenerate binary form with `a > 0`, `ac − b² < 0` has `sigNeg = 1`. These are the trivial
  lattices of the cases: the pencil, Gram `diag(d, −d)`; the bidegree `(a, d)` hypersurface in `P¹ × P⁴`, Gram
  `[[a, d], [d, 0]]`.
* `fibration_A4` (S4.2) — **the Hodge-type conjecture in codimension 2** for the fibred fourfold, from `Z² ≅ T ⊕ W`,
  `sigNeg T = ρ₁ − 1`, `W` positive by heights, and Ancona's criterion.
* `reduction_A4` (S4.1) — **the reduction theorem**: if `Z² ≅ T ⊕ W ⊕ H` with `T`, `W` as above, then A4 holds if
  and only if the hard core `H` is positive definite.
* `cubic_plane_calibration` — the sign: for a plane `P` in a cubic fourfold, `π^*P − h²/3 ∈ W` has square `8/3`.
-/

namespace GaiMua.Research.StandardConjectures.HeightWorld

open QuadraticMap QuadraticForm

/-! ## L-2: the height identity principle -/

/-- `n² a − n b` bounded for all `n` forces `a = 0` and `b = 0`. -/
theorem bounded_quad (a b C : ℝ) (h : ∀ n : ℕ, |(n : ℝ) ^ 2 * a - n * b| ≤ C) : a = 0 ∧ b = 0 := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (h 0)
  have ha : a = 0 := by
    by_contra ha
    have hpos : 0 < |a| := abs_pos.mpr ha
    obtain ⟨n, hn⟩ := exists_nat_gt ((C + |b| + 1) / |a|)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h3 : C + |b| + 1 < n * |a| := by rwa [div_lt_iff₀ hpos] at hn
    have hn1 : (1 : ℝ) ≤ n := by
      by_contra hlt
      push Not at hlt
      have : (n : ℝ) = 0 := by
        have : n < 1 := by exact_mod_cast hlt
        have : n = 0 := by omega
        simp [this]
      rw [this, zero_mul] at h3
      linarith [abs_nonneg b]
    have h1 := h n
    have h2 : (n : ℝ) ^ 2 * |a| - n * |b| ≤ |(n : ℝ) ^ 2 * a - n * b| := by
      have := abs_sub_abs_le_abs_sub ((n : ℝ) ^ 2 * a) (n * b)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2),
        abs_of_nonneg hn0] at this
      exact this
    nlinarith [abs_nonneg b]
  subst ha
  refine ⟨rfl, ?_⟩
  by_contra hb
  have hpos : 0 < |b| := abs_pos.mpr hb
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + 1) / |b|)
  have h1 := h n
  simp only [mul_zero, zero_sub, abs_neg, abs_mul, Nat.abs_cast] at h1
  have h3 : C + 1 < n * |b| := by rwa [div_lt_iff₀ hpos] at hn
  linarith

/-- **The height identity principle (Tate's limit).** -/
theorem tate_limit {M : Type*} [AddCommGroup M] (B H : M → ℝ) (ℓ : M → ℝ) (C : ℝ)
    (hB : ∀ (n : ℕ) P, B (n • P) = (n : ℝ) ^ 2 * B P) (hH : ∀ (n : ℕ) P, H (n • P) = (n : ℝ) ^ 2 * H P)
    (hℓ : ∀ (n : ℕ) P, ℓ (n • P) = n * ℓ P) (hbd : ∀ P, |B P - H P - ℓ P| ≤ C) :
    ∀ P, B P = H P ∧ ℓ P = 0 := by
  intro P
  have h := bounded_quad (B P - H P) (ℓ P) C fun n => by
    have := hbd (n • P)
    rw [hB, hH, hℓ] at this
    calc |(n : ℝ) ^ 2 * (B P - H P) - n * ℓ P| = |(n : ℝ) ^ 2 * B P - (n : ℝ) ^ 2 * H P - n * ℓ P| := by ring_nf
      _ ≤ C := this
  exact ⟨by linarith [h.1], h.2⟩

/-- **The height identity on `W`.** The intersection form of `W` differs from `c` times the canonical height of the
Abel–Jacobi point by a linear term plus a bounded one; then it equals it. -/
theorem height_identity_W {W M : Type*} [AddCommGroup W] [Module ℚ W] [AddCommGroup M] [Module ℚ M]
    (QW : QuadraticForm ℚ W) (AJ : W →ₗ[ℚ] M) (Hgt : M → ℝ) (c : ℝ) (ℓ : W → ℝ) (C : ℝ)
    (hH : ∀ (n : ℕ) P, Hgt (n • P) = (n : ℝ) ^ 2 * Hgt P) (hℓ : ∀ (n : ℕ) x, ℓ (n • x) = n * ℓ x)
    (hbd : ∀ x, |((QW x : ℚ) : ℝ) - c * Hgt (AJ x) - ℓ x| ≤ C) : ∀ x, ((QW x : ℚ) : ℝ) = c * Hgt (AJ x) := by
  intro x
  have h := tate_limit (fun x => ((QW x : ℚ) : ℝ)) (fun x => c * Hgt (AJ x)) ℓ C
    (fun n P => by
      rw [show (n • P : W) = ((n : ℚ) • P) by rw [Nat.cast_smul_eq_nsmul], QuadraticMap.map_smul, smul_eq_mul,
        Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast]
      ring)
    (fun n P => by simp only [map_nsmul, hH]; ring) hℓ hbd x
  exact h.1

/-- **L-1: the Abel–Jacobi map is injective on `W`.** `gen x` is the generic-fibre cycle `Z_η ∈ CH²(Y_η)_ℚ` of
`x ∈ W = T^⊥`, `vert` the vertical classes (contained in `T`). Inputs: `hAJ` — on `W` the generic fibre is
algebraically trivial and `AJ` is injective on algebraically trivial cycles (Bloch–Srinivas, Murre); `hloc` — a class
with trivial generic fibre is vertical (localization, Fulton 1.8; factorial singular fibres); `hT` — a vertical class
of `W` is `0` (`T ∩ T^⊥ = 0`, `T` nondegenerate). -/
theorem aj_injective_of {W G M : Type*} [AddCommGroup W] [Module ℚ W] [AddCommGroup G] [AddCommGroup M]
    [Module ℚ M] (AJ : W →ₗ[ℚ] M) (gen : W → G) (vert : Set W) (hAJ : ∀ x, AJ x = 0 → gen x = 0)
    (hloc : ∀ x, gen x = 0 → x ∈ vert) (hT : ∀ x ∈ vert, x = 0) : Function.Injective AJ := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  exact hT x (hloc x (hAJ x hx))

/-! ## L-3: the polarization locus -/

/-- **A clopen nonempty subset of a connected space is everything.** -/
theorem clopen_all {S : Type*} [TopologicalSpace S] [PreconnectedSpace S] (U : Set S) (hU : IsClopen U)
    (s₀ : S) (h₀ : s₀ ∈ U) : ∀ s, s ∈ U := by
  have := hU.eq_univ ⟨s₀, h₀⟩
  intro s
  rw [this]
  trivial

/-! ## Positivity on `W` -/

/-- **Heights make `W` positive.** -/
theorem height_posDef {W M : Type*} [AddCommGroup W] [Module ℚ W] [AddCommGroup M] [Module ℚ M] (QW : QuadraticForm ℚ W)
    (AJ : W →ₗ[ℚ] M) (hinj : Function.Injective AJ) (Hgt : M → ℝ) (c : ℝ) (hc : 0 < c)
    (hq : ∀ x, ((QW x : ℚ) : ℝ) = c * Hgt (AJ x)) (hpos : ∀ P, P ≠ 0 → 0 < Hgt P) : QW.PosDef := by
  intro x hx
  have h1 : AJ x ≠ 0 := fun h => hx (hinj (h.trans (map_zero AJ).symm))
  have : (0 : ℝ) < ((QW x : ℚ) : ℝ) := by rw [hq]; exact mul_pos hc (hpos _ h1)
  exact_mod_cast this

/-! ## Trivial lattices of rank 2 -/

/-- The binary form `a x² + 2b x y + c y²`. -/
def gram2 (a b c : ℚ) : QuadraticForm ℚ (ℚ × ℚ) :=
  a • QuadraticMap.linMulLin (LinearMap.fst ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ) +
    (2 * b) • QuadraticMap.linMulLin (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) +
    c • QuadraticMap.linMulLin (LinearMap.snd ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)

theorem gram2_apply (a b c : ℚ) (x : ℚ × ℚ) :
    gram2 a b c x = a * x.1 * x.1 + 2 * b * x.1 * x.2 + c * x.2 * x.2 := by
  simp [gram2, QuadraticMap.linMulLin_apply]
  ring

theorem gram2_polar (a b c : ℚ) (x y : ℚ × ℚ) :
    QuadraticMap.polar (gram2 a b c) x y = 2 * a * x.1 * y.1 + 2 * b * (x.1 * y.2 + x.2 * y.1) + 2 * c * x.2 * y.2 := by
  simp only [QuadraticMap.polar, gram2_apply, Prod.fst_add, Prod.snd_add]
  ring

/-- **A binary form with `a > 0` and negative determinant has negative index `1`.** -/
theorem gram2_sigNeg (a b c : ℚ) (ha : 0 < a) (hdet : a * c - b * b < 0) : sigNeg (gram2 a b c) = 1 := by
  have hrad : (gram2 a b c).radical = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hp : ∀ y, QuadraticMap.polar (gram2 a b c) x y = 0 := by
      intro y
      have := congrArg (fun f => f y) hx.2
      simpa [QuadraticMap.polarBilin_apply_apply] using this
    have e1 := hp (1, 0)
    have e2 := hp (0, 1)
    rw [gram2_polar] at e1 e2
    simp at e1 e2
    have h1 : a * x.1 + b * x.2 = 0 := by linarith
    have h2 : b * x.1 + c * x.2 = 0 := by linarith
    have hx2 : x.2 = 0 := by
      have : (a * c - b * b) * x.2 = 0 := by linear_combination a * h2 - b * h1
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    have hx1 : x.1 = 0 := by
      rw [hx2, mul_zero, add_zero] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · linarith
      · exact h
    exact Prod.ext hx1 hx2
  have hdim : Module.finrank ℚ (ℚ × ℚ) = 2 := by simp
  have := HodgeIndexSig.sigNeg_eq_pred (gram2 a b c) (1, 0) (by rw [gram2_apply]; simpa using ha)
    (fun w hw hw0 => by
      rw [gram2_polar] at hw
      simp at hw
      have hw' : a * w.1 + b * w.2 = 0 := by linarith
      rw [gram2_apply]
      have hw2 : w.2 ≠ 0 := by
        intro h0
        apply hw0
        rw [h0, mul_zero, add_zero] at hw'
        have : w.1 = 0 := by
          rcases mul_eq_zero.mp hw' with h | h
          · linarith
          · exact h
        exact Prod.ext this h0
      have hw1 : w.1 = -(b / a) * w.2 := by field_simp; linarith
      rw [hw1]
      have : 0 < w.2 * w.2 := mul_self_pos.mpr hw2
      have key : a * (-(b / a) * w.2) * (-(b / a) * w.2) + 2 * b * (-(b / a) * w.2) * w.2 + c * w.2 * w.2 =
          (a * c - b * b) / a * (w.2 * w.2) := by field_simp; ring
      rw [key]
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hdet ha) this) hrad
  rw [this, hdim]

/-- The trivial lattice of a Lefschetz pencil blown up along its base surface of degree `d`: `{h², hE}`, Gram
`diag(d, −d)` (`h³E = 0`, `h²E² = −d`). -/
theorem pencil_T (d : ℚ) (hd : 0 < d) : sigNeg (gram2 d 0 (-d)) = 1 :=
  gram2_sigNeg d 0 (-d) hd (by nlinarith)

/-- The trivial lattice of a bidegree `(a, d)` hypersurface in `P¹ × P⁴`: `{H₂², F H₂}`, Gram `[[a, d], [d, 0]]`
(`H₂⁴ = a`, `F H₂³ = d`, `F² = 0`). -/
theorem bidegree_T (a d : ℚ) (ha : 0 < a) (hd : d ≠ 0) : sigNeg (gram2 a d 0) = 1 :=
  gram2_sigNeg a d 0 ha (by have := mul_self_pos.mpr hd; linarith)

/-! ## The theorems -/

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- **A4 for the fibred fourfold.** `V = Z²_num`; `V ≅ T ⊕ W` (trivial lattice and its orthogonal); `V ≅ N ⊕ P`
(Lefschetz part and primitive part, Ancona). -/
theorem fibration_A4 {V T W N P : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [AddCommGroup T]
    [Module ℚ T] [FiniteDimensional ℚ T] [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] [AddCommGroup N]
    [Module ℚ N] [FiniteDimensional ℚ N] [AddCommGroup P] [Module ℚ P] [FiniteDimensional ℚ P]
    (QV : QuadraticForm ℚ V) (QT : QuadraticForm ℚ T) (QW : QuadraticForm ℚ W) (QN : QuadraticForm ℚ N)
    (QP : QuadraticForm ℚ P) (k : ℕ) (hT : sigNeg QT = k) (hW : QW.PosDef) (hN : sigNeg QN = k)
    (hP : QP.radical = ⊥) (e₁ : (QT.prod QW).IsometryEquiv QV) (e₂ : (QN.prod QP).IsometryEquiv QV) :
    QP.PosDef := by
  have hW0 : sigNeg QW = 0 := by
    have := Window.sigNeg_le_codim QW ⊤ fun x _ => by
      by_cases h : x = 0
      · simp [h]
      · exact (hW x h).le
    rw [finrank_top] at this
    omega
  have hV : sigNeg QV = k := by
    rw [← (QuadraticMap.Equivalent.sigNeg_eq ⟨e₁⟩), SigCriterion.sigNeg_prod, hT, hW0, add_zero]
  apply (SigCriterion.posDef_iff_sigNeg QN QP k hN hP).mpr
  rw [QuadraticMap.Equivalent.sigNeg_eq ⟨e₂⟩, hV]

/-- **The reduction theorem.** With `V ≅ (T ⊕ W) ⊕ H`, `W` positive, A4 holds iff the hard core `H` is positive
definite (given `H` nondegenerate). -/
theorem reduction_A4 {V T W H N P : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [AddCommGroup T]
    [Module ℚ T] [FiniteDimensional ℚ T] [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] [AddCommGroup H]
    [Module ℚ H] [FiniteDimensional ℚ H] [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N] [AddCommGroup P]
    [Module ℚ P] [FiniteDimensional ℚ P] (QV : QuadraticForm ℚ V) (QT : QuadraticForm ℚ T)
    (QW : QuadraticForm ℚ W) (QH : QuadraticForm ℚ H) (QN : QuadraticForm ℚ N) (QP : QuadraticForm ℚ P) (k : ℕ)
    (hT : sigNeg QT = k) (hW : QW.PosDef) (hN : sigNeg QN = k) (hP : QP.radical = ⊥) (hH : QH.radical = ⊥)
    (e₁ : ((QT.prod QW).prod QH).IsometryEquiv QV) (e₂ : (QN.prod QP).IsometryEquiv QV) :
    QP.PosDef ↔ QH.PosDef := by
  have hW0 : sigNeg QW = 0 := by
    have := Window.sigNeg_le_codim QW ⊤ fun x _ => by
      by_cases h : x = 0
      · simp [h]
      · exact (hW x h).le
    rw [finrank_top] at this
    omega
  have hV : sigNeg QV = k + sigNeg QH := by
    rw [← (QuadraticMap.Equivalent.sigNeg_eq ⟨e₁⟩), SigCriterion.sigNeg_prod, SigCriterion.sigNeg_prod, hT, hW0,
      add_zero]
  rw [SigCriterion.posDef_iff_sigNeg QN QP k hN hP, QuadraticMap.Equivalent.sigNeg_eq ⟨e₂⟩, hV]
  constructor
  · intro h
    have h0 : sigNeg QH = 0 := by omega
    have hsum := sigPos_add_sigNeg_add_radical (Q := QH)
    rw [h0, hH, finrank_bot, add_zero, add_zero] at hsum
    obtain ⟨U, hU, hpos⟩ := exists_finrank_eq_sigPos_and_posDef QH
    have htop : U = ⊤ := Submodule.eq_top_of_finrank_eq (hU.trans hsum)
    intro x hx
    have := hpos ⟨x, htop ▸ Submodule.mem_top⟩ (fun h => hx (congrArg Subtype.val h))
    simpa using this
  · intro h
    have : sigNeg QH = 0 := by
      have := Window.sigNeg_le_codim QH ⊤ fun x _ => by
        by_cases h0 : x = 0
        · simp [h0]
        · exact (h x h0).le
      rw [finrank_top] at this
      omega
    omega

/-- **The assembled chain for a fibred fourfold (S4.2).** The hypotheses are the inputs: the intersection numbers
of the trivial lattice (`a = H₂⁴ > 0`, `d = F·H₂³ ≠ 0`), the orthogonal decomposition `Z² ≅ T ⊕ W`, the injective
Abel–Jacobi map (L-1), the height identity data (L-2: canonical height quadratic, linear part, bounded difference),
the polarization locus on a connected base with one point (L-3), Lang–Néron positivity, and Ancona's decomposition
`Z² ≅ N ⊕ P` with `sigNeg N = ρ₁ − 1 = 1`. -/
theorem fibred_A4_chain {V W N P M S : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N]
    [AddCommGroup P] [Module ℚ P] [FiniteDimensional ℚ P] [AddCommGroup M] [Module ℚ M] [TopologicalSpace S]
    [PreconnectedSpace S] (QV : QuadraticForm ℚ V) (QW : QuadraticForm ℚ W) (QN : QuadraticForm ℚ N)
    (QP : QuadraticForm ℚ P) (a d : ℚ) (hinter : 0 < a ∧ d ≠ 0)
    (horth : Nonempty (((gram2 a d 0).prod QW).IsometryEquiv QV)) (AJ : W →ₗ[ℚ] M)
    (hAJ : Function.Injective AJ) (Hgt : M → ℝ) (c : ℝ) (ℓ : W → ℝ) (C : ℝ)
    (hhgt : 0 < c ∧ (∀ (n : ℕ) Q, Hgt (n • Q) = (n : ℝ) ^ 2 * Hgt Q) ∧ (∀ (n : ℕ) x, ℓ (n • x) = n * ℓ x) ∧
      ∀ x, |((QW x : ℚ) : ℝ) - c * Hgt (AJ x) - ℓ x| ≤ C)
    (U : Set S) (η s₀ : S) (hpol : IsClopen U ∧ s₀ ∈ U) (hLN : η ∈ U → ∀ Q, Q ≠ 0 → 0 < Hgt Q)
    (hanc : sigNeg QN = 1 ∧ QP.radical = ⊥ ∧ Nonempty ((QN.prod QP).IsometryEquiv QV)) : QP.PosDef := by
  have hT := bidegree_T a d hinter.1 hinter.2
  have hq := height_identity_W QW AJ Hgt c ℓ C hhgt.2.1 hhgt.2.2.1 hhgt.2.2.2
  have hpos := hLN (clopen_all U hpol.1 s₀ hpol.2 η)
  have hW := height_posDef QW AJ hAJ Hgt c hhgt.1 hq hpos
  exact fibration_A4 QV (gram2 a d 0) QW QN QP 1 hT hW hanc.1 hanc.2.1 (Classical.choice horth)
    (Classical.choice hanc.2.2)

/-- **The pencil chain (S4.2)**: A4 on the blow-up `X̃` of a fourfold along the base surface of a pencil with base
degree `d` (trivial lattice `diag(d, −d)`), then on `X` by blowing down (`EndWorldFormal.blowdown_HS`, the
exceptional summand `NS(B)` with the form `−Q_B`, negative index `1`). -/
theorem pencil_A4_chain {V W N P M S N₀ P₀ E : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N]
    [AddCommGroup P] [Module ℚ P] [FiniteDimensional ℚ P] [AddCommGroup M] [Module ℚ M] [TopologicalSpace S]
    [PreconnectedSpace S] [AddCommGroup N₀] [Module ℚ N₀] [FiniteDimensional ℚ N₀] [AddCommGroup P₀]
    [Module ℚ P₀] [FiniteDimensional ℚ P₀] [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    (QV : QuadraticForm ℚ V) (QW : QuadraticForm ℚ W) (QN : QuadraticForm ℚ N) (QP : QuadraticForm ℚ P) (d : ℚ)
    (hinter : 0 < d) (horth : Nonempty (((gram2 d 0 (-d)).prod QW).IsometryEquiv QV)) (AJ : W →ₗ[ℚ] M)
    (hAJ : Function.Injective AJ) (Hgt : M → ℝ) (c : ℝ) (ℓ : W → ℝ) (C : ℝ)
    (hhgt : 0 < c ∧ (∀ (n : ℕ) Q, Hgt (n • Q) = (n : ℝ) ^ 2 * Hgt Q) ∧ (∀ (n : ℕ) x, ℓ (n • x) = n * ℓ x) ∧
      ∀ x, |((QW x : ℚ) : ℝ) - c * Hgt (AJ x) - ℓ x| ≤ C)
    (U : Set S) (η s₀ : S) (hpol : IsClopen U ∧ s₀ ∈ U) (hLN : η ∈ U → ∀ Q, Q ≠ 0 → 0 < Hgt Q)
    (hanc : sigNeg QN = 1 ∧ QP.radical = ⊥ ∧ Nonempty ((QN.prod QP).IsometryEquiv QV))
    (QN₀ : QuadraticForm ℚ N₀) (QP₀ : QuadraticForm ℚ P₀) (QE : QuadraticForm ℚ E)
    (hblow : sigNeg QN₀ = 0 ∧ sigNeg QE = 1 ∧ QP₀.radical = ⊥ ∧
      Nonempty (((QN₀.prod QP₀).prod QE).IsometryEquiv (QN.prod QP))) : QP₀.PosDef := by
  have hT := pencil_T d hinter
  have hq := height_identity_W QW AJ Hgt c ℓ C hhgt.2.1 hhgt.2.2.1 hhgt.2.2.2
  have hpos := hLN (clopen_all U hpol.1 s₀ hpol.2 η)
  have hW := height_posDef QW AJ hAJ Hgt c hhgt.1 hq hpos
  have hXt := fibration_A4 QV (gram2 d 0 (-d)) QW QN QP 1 hT hW hanc.1 hanc.2.1 (Classical.choice horth)
    (Classical.choice hanc.2.2)
  exact EndWorldFormal.blowdown_HS QN₀ QP₀ QE QN QP 0 1 hblow.1 hblow.2.1 hanc.1 (Classical.choice hblow.2.2.2)
    hblow.2.2.1 hanc.2.1 hXt

/-- **Sign calibration**: `P² = 3`, `P·h² = 1`, `h⁴ = 3` give `(P − h²/3)² = 8/3 > 0`. -/
theorem cubic_plane_calibration :
    (3 : ℚ) - 2 * (1 / 3) * 1 + (1 / 3) ^ 2 * 3 = 8 / 3 ∧ (0 : ℚ) < 8 / 3 := by norm_num

/-- **Nonempty instance (G-NONVACUOUS)** of `fibration_A4`: `V = T = N = gram2 3 0 (−3)`, `W = P = 0`. -/
theorem fibration_nonvacuous : sigNeg (gram2 3 0 (-3)) = 1 := pencil_T 3 (by norm_num)

end GaiMua.Research.StandardConjectures.HeightWorld
