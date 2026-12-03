import GaiMua.Research.StandardConjectures.EndTypeAlg
import GaiMua.Research.StandardConjectures.MotiveBlocks

/-!
# The Lefschetz–Néron–Severi piece of a product of two surfaces (M5, P5.6)

This file replaces the analysis edge `selfprod-pieces` (status C) by a theorem.

Let `S₁, S₂` be surfaces with `b₁ = 0`, with Néron–Severi Gram matrices `A₁, A₂` and ample classes `h₁, h₂`. Hodge
index says `h_iᵀ A_i h_i > 0` and `A_i` is negative definite on `(A_i h_i)^⊥`. On `S₁ × S₂` take
`L = h₁ ⊗ 1 + 1 ⊗ h₂`. The classes of `H⁰ ⊗ H⁴ ⊕ H⁴ ⊗ H⁰ ⊕ NS₁ ⊗ NS₂` are
`x = a (1 ⊗ pt) + b (pt ⊗ 1) + M`, with `M` a `ρ₁ × ρ₂` matrix. By Künneth:
* `x² = 2ab + tr(Mᵀ A₁ M A₂)`;
* `x` is primitive iff `a h₁ + M A₂ h₂ = 0` and `b h₂ + Mᵀ A₁ h₁ = 0`.

* `trace_pos` — `tr(Xᵀ P X R) > 0` for `P, R` positive definite and `X ≠ 0` (Kronecker).
* `negdef_shift` — `A − (2/d) u uᵀ` is negative definite on the whole space, `u = A h`, `d = hᵀ A h`.
* `lefns_pos` — **every nonzero primitive class of this piece has positive square**:
  `x² = 3a² d₁/d₂ + tr(M₀ᵀ A₁' M₀ A₂')` with `M₀ = M + (a/d₂) h₁h₂ᵀ`.
-/

namespace GaiMua.Research.StandardConjectures.ProductPieces

open Matrix

/-- **The trace of a tensor product of positive definite forms.** -/
theorem trace_pos {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (P : Matrix m m ℝ) (R : Matrix n n ℝ) (hP : P.PosDef) (hR : R.PosDef) (X : Matrix m n ℝ) (hX : X ≠ 0) :
    0 < trace (Xᵀ * P * X * R) := by
  have hK := hP.kronecker hR
  set w : m × n → ℝ := fun p => X p.1 p.2 with hw
  have hw0 : w ≠ 0 := by
    intro h
    apply hX
    ext i j
    exact congrFun h (i, j)
  have hpos := hK.dotProduct_mulVec_pos hw0
  have hRs : ∀ j l : n, R l j = R j l := fun j l => by
    have := hR.isHermitian.apply j l
    simpa using this
  convert hpos using 1
  simp only [trace, diag, Matrix.mul_apply, transpose_apply, dotProduct, Matrix.mulVec, kroneckerMap_apply,
    Fintype.sum_prod_type, hw, star_trivial, Finset.sum_mul, Finset.mul_sum]
  calc ∑ j, ∑ l, ∑ k, ∑ i, X i j * P i k * X k l * R l j
      = ∑ j, ∑ l, ∑ i, ∑ k, X i j * P i k * X k l * R l j :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ l, ∑ k, X i j * P i k * X k l * R l j :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ l, ∑ k, X i j * P i k * X k l * R l j := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, ∑ l, X i j * P i k * X k l * R l j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, ∑ l, X i j * (P i k * R j l * X k l) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [hRs]
        ring

/-- **Hodge index, shifted.** -/
theorem negdef_shift {ρ : ℕ} (A : Matrix (Fin ρ) (Fin ρ) ℝ) (hA : Aᵀ = A) (h : Fin ρ → ℝ)
    (hd : 0 < h ⬝ᵥ (A *ᵥ h))
    (hneg : ∀ w, w ⬝ᵥ (A *ᵥ h) = 0 → w ≠ 0 → w ⬝ᵥ (A *ᵥ w) < 0) :
    (-(A - (2 / (h ⬝ᵥ (A *ᵥ h))) • vecMulVec (A *ᵥ h) (A *ᵥ h))).PosDef := by
  set u := A *ᵥ h with hu
  set d := h ⬝ᵥ u with hdd
  have hsymm : ∀ x y : Fin ρ → ℝ, x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
    intro x y
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun w hw => ?_
  · have hAij : ∀ i j, A j i = A i j := fun i j => by
      have := congrFun (congrFun hA i) j
      simpa using this
    ext i j
    simp [conjTranspose_apply, vecMulVec_apply, hAij, mul_comm]
  · simp only [star_trivial]
    have hvm : ∀ y : Fin ρ → ℝ, vecMulVec u u *ᵥ y = (u ⬝ᵥ y) • u := by
      intro y
      ext i
      simp [vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
    rw [neg_mulVec, sub_mulVec, smul_mulVec, hvm, dotProduct_neg, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    set t := (u ⬝ᵥ w) / d with ht
    set w0 := w - t • h with hw0
    have hw0u : w0 ⬝ᵥ u = 0 := by
      rw [hw0, sub_dotProduct, smul_dotProduct, ht, smul_eq_mul, ← hdd, dotProduct_comm u w]
      field_simp
      ring
    have hwdec : w = t • h + w0 := by rw [hw0]; abel
    have hcross : h ⬝ᵥ (A *ᵥ w0) = 0 := by rw [hsymm, ← hu, hw0u]
    have hexp : w ⬝ᵥ (A *ᵥ w) = t ^ 2 * d + w0 ⬝ᵥ (A *ᵥ w0) := by
      rw [hwdec, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, hcross, ← hu, ← hdd, hsymm w0 h, hcross]
      simp only [smul_eq_mul]
      ring
    have huw : u ⬝ᵥ w = t * d := by rw [ht]; field_simp
    rw [dotProduct_comm w u, hexp, huw]
    by_cases h0 : w0 = 0
    · have ht0 : t ≠ 0 := by
        intro htz
        apply hw
        rw [hwdec, htz, h0, zero_smul, add_zero]
      rw [h0]
      simp only [mulVec_zero, dotProduct_zero, add_zero]
      have : 0 < t ^ 2 * d := by positivity
      field_simp
      nlinarith [this]
    · have hneg0 := hneg w0 hw0u h0
      have : 0 ≤ t ^ 2 * d := by positivity
      field_simp
      nlinarith [this, hneg0]

theorem trace_mul_vecMulVec {q : ℕ} (N : Matrix (Fin q) (Fin q) ℝ) (u : Fin q → ℝ) :
    trace (N * vecMulVec u u) = u ⬝ᵥ (N *ᵥ u) := by
  simp only [trace, diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem vecMulVec_mulVec' {q : ℕ} (u z : Fin q → ℝ) : vecMulVec u u *ᵥ z = (u ⬝ᵥ z) • u := by
  ext i
  simp [vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

theorem dot_transpose {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (x : Fin p → ℝ) (y : Fin q → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = (Mᵀ *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, mulVec_transpose]

/-- **The Lefschetz–Néron–Severi piece is positive.** -/
theorem lefns_pos {ρ₁ ρ₂ : ℕ} (A₁ : Matrix (Fin ρ₁) (Fin ρ₁) ℝ) (A₂ : Matrix (Fin ρ₂) (Fin ρ₂) ℝ)
    (hA₁ : A₁ᵀ = A₁) (hA₂ : A₂ᵀ = A₂) (h₁ : Fin ρ₁ → ℝ) (h₂ : Fin ρ₂ → ℝ)
    (hd₁ : 0 < h₁ ⬝ᵥ (A₁ *ᵥ h₁)) (hd₂ : 0 < h₂ ⬝ᵥ (A₂ *ᵥ h₂))
    (hneg₁ : ∀ w, w ⬝ᵥ (A₁ *ᵥ h₁) = 0 → w ≠ 0 → w ⬝ᵥ (A₁ *ᵥ w) < 0)
    (hneg₂ : ∀ w, w ⬝ᵥ (A₂ *ᵥ h₂) = 0 → w ≠ 0 → w ⬝ᵥ (A₂ *ᵥ w) < 0)
    (a b : ℝ) (M : Matrix (Fin ρ₁) (Fin ρ₂) ℝ) (hp₁ : a • h₁ + M *ᵥ (A₂ *ᵥ h₂) = 0)
    (hp₂ : b • h₂ + Mᵀ *ᵥ (A₁ *ᵥ h₁) = 0) (h0 : a ≠ 0 ∨ b ≠ 0 ∨ M ≠ 0) :
    0 < 2 * a * b + trace (Mᵀ * A₁ * M * A₂) := by
  have hP₁ := negdef_shift A₁ hA₁ h₁ hd₁ hneg₁
  have hP₂ := negdef_shift A₂ hA₂ h₂ hd₂ hneg₂
  set u₁ := A₁ *ᵥ h₁ with hu₁
  set u₂ := A₂ *ᵥ h₂ with hu₂
  set d₁ := h₁ ⬝ᵥ u₁ with hdd₁
  set d₂ := h₂ ⬝ᵥ u₂ with hdd₂
  set A₁' := A₁ - (2 / d₁) • vecMulVec u₁ u₁ with hA₁'
  set A₂' := A₂ - (2 / d₂) • vecMulVec u₂ u₂ with hA₂'
  have hMu : M *ᵥ u₂ = -a • h₁ := by rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]; exact hp₁
  have hMtu : Mᵀ *ᵥ u₁ = -b • h₂ := by rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]; exact hp₂
  have hd₁' : u₁ ⬝ᵥ h₁ = d₁ := by rw [hdd₁, dotProduct_comm]
  have hd₂' : u₂ ⬝ᵥ h₂ = d₂ := by rw [hdd₂, dotProduct_comm]
  have hab : a * d₁ = b * d₂ := by
    have e1 : u₁ ⬝ᵥ (M *ᵥ u₂) = -a * d₁ := by rw [hMu, dotProduct_smul, hd₁', smul_eq_mul]
    have e2 : u₁ ⬝ᵥ (M *ᵥ u₂) = -b * d₂ := by
      rw [dot_transpose, hMtu, smul_dotProduct, dotProduct_comm, hd₂', smul_eq_mul]
    linarith
  -- the shifted forms on the special vectors
  have hA1h : h₁ ⬝ᵥ (A₁' *ᵥ h₁) = -d₁ := by
    rw [hA₁', sub_mulVec, smul_mulVec, vecMulVec_mulVec', dotProduct_sub, dotProduct_smul, dotProduct_smul,
      hd₁', ← hdd₁, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hA2h : h₂ ⬝ᵥ (A₂' *ᵥ h₂) = -d₂ := by
    rw [hA₂', sub_mulVec, smul_mulVec, vecMulVec_mulVec', dotProduct_sub, dotProduct_smul, dotProduct_smul,
      hd₂', ← hdd₂, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  -- expansion of the trace
  have hA₁e : A₁ = A₁' + (2 / d₁) • vecMulVec u₁ u₁ := by rw [hA₁']; abel
  have hA₂e : A₂ = A₂' + (2 / d₂) • vecMulVec u₂ u₂ := by rw [hA₂']; abel
  have t1 : trace (Mᵀ * A₁' * M * vecMulVec u₂ u₂) = a ^ 2 * (h₁ ⬝ᵥ (A₁' *ᵥ h₁)) := by
    rw [trace_mul_vecMulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMu, dot_transpose,
      transpose_transpose, hMu, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have t2 : trace (Mᵀ * vecMulVec u₁ u₁ * M * A₂') = b ^ 2 * (h₂ ⬝ᵥ (A₂' *ᵥ h₂)) := by
    rw [show Mᵀ * vecMulVec u₁ u₁ * M * A₂' = Mᵀ * (vecMulVec u₁ u₁ * (M * A₂')) by
      simp only [Matrix.mul_assoc], trace_mul_comm, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
      ← Matrix.mul_assoc (M * A₂'), trace_mul_vecMulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMtu,
      dot_transpose, hMtu, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have t3 : trace (Mᵀ * vecMulVec u₁ u₁ * M * vecMulVec u₂ u₂) = (a * d₁) ^ 2 := by
    rw [trace_mul_vecMulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMu, mulVec_smul,
      vecMulVec_mulVec', hd₁', mulVec_smul, mulVec_smul, dotProduct_smul, dotProduct_smul,
      dot_transpose, transpose_transpose, hMu, smul_dotProduct, ← hdd₁, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hexp : trace (Mᵀ * A₁ * M * A₂) = trace (Mᵀ * (-A₁') * M * (-A₂'))
      + (2 / d₂) * (a ^ 2 * (h₁ ⬝ᵥ (A₁' *ᵥ h₁))) + (2 / d₁) * (b ^ 2 * (h₂ ⬝ᵥ (A₂' *ᵥ h₂)))
      + (2 / d₁) * (2 / d₂) * (a * d₁) ^ 2 := by
    rw [← t1, ← t2, ← t3]
    conv_lhs => rw [hA₁e, hA₂e]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, trace_add, trace_smul,
      smul_eq_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    ring
  rw [hexp, hA1h, hA2h]
  have hd₁0 : d₁ ≠ 0 := ne_of_gt hd₁
  have hd₂0 : d₂ ≠ 0 := ne_of_gt hd₂
  have hb : b = a * d₁ / d₂ := by field_simp; linarith
  have hval : 2 * a * b + (trace (Mᵀ * (-A₁') * M * (-A₂')) + 2 / d₂ * (a ^ 2 * -d₁) + 2 / d₁ * (b ^ 2 * -d₂)
      + 2 / d₁ * (2 / d₂) * (a * d₁) ^ 2) = trace (Mᵀ * (-A₁') * M * (-A₂')) + 2 * a ^ 2 * d₁ / d₂ := by
    rw [hb]
    field_simp
    ring
  rw [hval]
  by_cases hM : M = 0
  · exfalso
    have ha : a = 0 := by
      have h1ne : h₁ ≠ 0 := by
        intro hz
        rw [hdd₁, hz, zero_dotProduct] at hd₁
        exact lt_irrefl _ hd₁
      have := hMu
      rw [hM, zero_mulVec] at this
      rcases smul_eq_zero.mp this.symm with h | h
      · exact neg_eq_zero.mp h
      · exact absurd h h1ne
    have hb0 : b = 0 := by rw [hb, ha]; simp
    rcases h0 with h | h | h
    · exact h ha
    · exact h hb0
    · exact h hM
  · have h1 := trace_pos (-A₁') (-A₂') hP₁ hP₂ M hM
    have h2 : 0 ≤ 2 * a ^ 2 * d₁ / d₂ := by positivity
    linarith

end GaiMua.Research.StandardConjectures.ProductPieces
