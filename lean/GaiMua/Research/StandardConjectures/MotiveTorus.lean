import GaiMua.Research.StandardConjectures.EdgesP37

/-!
# The torus edge: from liftings that preserve a torus to positivity on every algebraic class (M5, P3.8)

The motive `h²_tr(X)` of a `K3^[2]`-type fourfold over `F_q` carries the Frobenius `π` and the algebra of its
algebraic correspondences; an algebraic class `φ` of `Sym² T(X)` is a self-adjoint endomorphism commuting with `π`.
Ito–Ito–Koshikawa (Thm 1.7 / Thm 9.7 of arXiv:1809.09604, for K3 surfaces) lift `X` to characteristic 0 so that a
chosen **maximal torus** of Kisin's group `I` acts by Hodge isometries on the lifting. The commutative algebra
`ℚ[π, φ]` is stable under the adjoint `†`; its unitary group lies in a maximal torus of `I`. This file shows, with
no geometry, that **if the normalized Frobenius `w = π/q` and one Cayley unitary of `ℚ[π, φ]` commute with the Weil
operator `C` of a lifting, then `φ` commutes with `C`**, hence (`CMEdge.rosati_op`) `tr(φ²) > 0`:

* `cayley_unitary` — for `φ` self-adjoint and `s` skew, commuting, `u = (1 + φ s)(1 − φ s)⁻¹` is `Q`-unitary;
* `commutes_of_cayley` — if `u` commutes with `C`, so does `φ s` (`2 (1 − φ s)⁻¹ = u + 1`);
* `hodge_of_unitaries` — with `s = w − w⁻¹` invertible (no eigenvalue `±q`) and `w` commuting with `C`,
  `φ = (φ s) s⁻¹` commutes with `C`;
* `edge_torus` — on a world of `K3^[2]` type: if for every algebraic class there is such a lifting (classwise; the
  lifting may depend on the class, as the torus does), the transcendental trace form is positive;
* `tblock_of_noT` — with no transcendental class (supersingular: all of `H²` algebraic) `TBlockPos` holds.

The geometric input — liftings preserving a maximal torus for `K3^[n]`-type varieties, the analogue of IIK Thm 1.7
through Z. Yang's Kuga–Satake period map — is a literature or conjecture node, not proved here.
-/

namespace GaiMua.Research.StandardConjectures.MotiveTorus

open Matrix GaiMua.Research.StandardConjectures.Atlas GaiMua.Research.StandardConjectures.Fujiki

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **The Cayley transform is unitary.** -/
theorem cayley_unitary (Q φ s M : Matrix n n ℝ) (hφ : φᵀ * Q = Q * φ) (hs : sᵀ * Q = -(Q * s))
    (hc : φ * s = s * φ) (hM2 : (1 - φ * s) * M = 1) :
    ((1 + φ * s) * M)ᵀ * Q * ((1 + φ * s) * M) = Q := by
  set N := φ * s with hNdef
  have hN : Nᵀ * Q = -(Q * N) := by
    calc Nᵀ * Q = sᵀ * (φᵀ * Q) := by rw [hNdef, transpose_mul, mul_assoc]
      _ = -(Q * N) := by rw [hφ, ← mul_assoc, hs, neg_mul, mul_assoc, ← hc]
  have h1 : (1 + N)ᵀ * Q = Q * (1 - N) := by
    rw [transpose_add, transpose_one, add_mul, one_mul, hN, mul_sub, mul_one, sub_eq_add_neg]
  have h2 : Q * (1 + N) = (1 - N)ᵀ * Q := by
    rw [transpose_sub, transpose_one, sub_mul, one_mul, hN, mul_add, mul_one, sub_neg_eq_add]
  have hcomm : (1 - N) * (1 + N) = (1 + N) * (1 - N) := by noncomm_ring
  calc ((1 + N) * M)ᵀ * Q * ((1 + N) * M) = Mᵀ * ((1 + N)ᵀ * Q) * ((1 + N) * M) := by
        rw [transpose_mul]; simp only [mul_assoc]
    _ = Mᵀ * Q * ((1 - N) * (1 + N)) * M := by rw [h1]; simp only [mul_assoc]
    _ = Mᵀ * (Q * (1 + N)) * ((1 - N) * M) := by rw [hcomm]; simp only [mul_assoc]
    _ = Mᵀ * (1 - N)ᵀ * Q := by rw [h2, hM2, mul_one, mul_assoc]
    _ = Q := by rw [← transpose_mul, hM2, transpose_one, one_mul]

/-- **A Cayley unitary commuting with `C` makes its generator commute with `C`.** -/
theorem commutes_of_cayley (C N M : Matrix n n ℝ) (hM1 : M * (1 - N) = 1) (hM2 : (1 - N) * M = 1)
    (hu : (1 + N) * M * C = C * ((1 + N) * M)) : N * C = C * N := by
  have h2 : (1 + N) + (1 - N) = (2 : ℝ) • (1 : Matrix n n ℝ) := by rw [two_smul]; abel
  have h2M : (2 : ℝ) • M = (1 + N) * M + 1 := by
    calc (2 : ℝ) • M = ((1 + N) + (1 - N)) * M := by rw [h2, smul_mul_assoc, one_mul]
      _ = (1 + N) * M + (1 - N) * M := add_mul _ _ _
      _ = (1 + N) * M + 1 := by rw [hM2]
  have hMC : M * C = C * M := by
    have : (2 : ℝ) • (M * C) = (2 : ℝ) • (C * M) := by
      rw [← smul_mul_assoc, h2M, add_mul, hu, one_mul, ← mul_smul_comm, h2M, mul_add, mul_one]
    exact smul_right_injective (Matrix n n ℝ) (two_ne_zero) this
  have h1N : (1 - N) * C = C * (1 - N) := by
    calc (1 - N) * C = (1 - N) * C * (M * (1 - N)) := by rw [hM1, mul_one]
      _ = (1 - N) * (C * M) * (1 - N) := by simp only [mul_assoc]
      _ = (1 - N) * (M * C) * (1 - N) := by rw [hMC]
      _ = ((1 - N) * M) * C * (1 - N) := by simp only [mul_assoc]
      _ = C * (1 - N) := by rw [hM2, one_mul]
  rw [sub_mul, mul_sub, one_mul, mul_one] at h1N
  exact sub_right_inj.mp h1N

/-- **Commuting with the Weil operator, from the normalized Frobenius and one Cayley unitary.** -/
theorem hodge_of_unitaries (C φ w wi si M : Matrix n n ℝ) (hwi : w * wi = 1) (hwi' : wi * w = 1)
    (hw : w * C = C * w) (hsi : (w - wi) * si = 1) (hsi' : si * (w - wi) = 1)
    (hM1 : M * (1 - φ * (w - wi)) = 1) (hM2 : (1 - φ * (w - wi)) * M = 1)
    (hu : (1 + φ * (w - wi)) * M * C = C * ((1 + φ * (w - wi)) * M)) : φ * C = C * φ := by
  have hN := commutes_of_cayley C (φ * (w - wi)) M hM1 hM2 hu
  have hwiC : wi * C = C * wi := by
    calc wi * C = wi * C * (w * wi) := by rw [hwi, mul_one]
      _ = wi * (w * C) * wi := by rw [hw]; simp only [mul_assoc]
      _ = C * wi := by rw [← mul_assoc, hwi', one_mul]
  have hsC : (w - wi) * C = C * (w - wi) := by rw [sub_mul, mul_sub, hw, hwiC]
  have hsiC : si * C = C * si := by
    calc si * C = si * C * ((w - wi) * si) := by rw [hsi, mul_one]
      _ = si * ((w - wi) * C) * si := by rw [hsC]; simp only [mul_assoc]
      _ = C * si := by rw [← mul_assoc, hsi', one_mul]
  have hφ : φ = φ * (w - wi) * si := by rw [mul_assoc, hsi, mul_one]
  calc φ * C = φ * (w - wi) * si * C := by rw [← hφ]
    _ = φ * (w - wi) * C * si := by rw [mul_assoc _ si, hsiC, ← mul_assoc]
    _ = C * (φ * (w - wi)) * si := by rw [hN]
    _ = C * φ := by rw [mul_assoc, ← hφ]

/-- **Edge (torus lifting), classwise, on a world of `K3^[2]` type.** -/
theorem edge_torus (W : FujikiWorld)
    (h : ∀ S, AlgClass W S → blockT W.isT S ≠ 0 →
      ∃ (P : CMEdge.PosOp (diagonal W.d)) (w wi si M : Matrix (Fin (W.k + 1)) (Fin (W.k + 1)) ℝ),
        w * wi = 1 ∧ wi * w = 1 ∧ w * P.C = P.C * w ∧ (w - wi) * si = 1 ∧ si * (w - wi) = 1 ∧
        M * (1 - blockT W.isT S * diagonal W.d * (w - wi)) = 1 ∧
        (1 - blockT W.isT S * diagonal W.d * (w - wi)) * M = 1 ∧
        (1 + blockT W.isT S * diagonal W.d * (w - wi)) * M * P.C =
          P.C * ((1 + blockT W.isT S * diagonal W.d * (w - wi)) * M)) : TBlockPos W :=
  edge_iso W (Rosati.selfBridge W) (by
    rintro R' ⟨S, hS, rfl⟩ h0
    obtain ⟨P, w, wi, si, M, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h S hS h0
    have hc := hodge_of_unitaries P.C _ w wi si M h1 h2 h3 h4 h5 h6 h7 h8
    have hsym : (blockT W.isT S)ᵀ = blockT W.isT S := by
      ext a b
      simp only [transpose_apply, blockT, hS.1 b a]
      by_cases ha : W.isT a = true <;> by_cases hb : W.isT b = true <;> simp [ha, hb]
    have hinv : diagonal W.d * P.C * (P.Li * P.Liᵀ) = 1 := by
      rw [← P.gram]
      calc P.Lᵀ * P.L * (P.Li * P.Liᵀ) = P.Lᵀ * (P.L * P.Li) * P.Liᵀ := by simp only [mul_assoc]
        _ = 1 := by rw [P.hL, mul_one, ← transpose_mul, P.hL', transpose_one]
    have hne : blockT W.isT S * diagonal W.d ≠ 0 := by
      intro hz
      apply h0
      calc blockT W.isT S = blockT W.isT S * (diagonal W.d * P.C * (P.Li * P.Liᵀ)) := by rw [hinv, mul_one]
        _ = (blockT W.isT S * diagonal W.d) * P.C * (P.Li * P.Liᵀ) := by simp only [mul_assoc]
        _ = 0 := by rw [hz, zero_mul, zero_mul]
    have hsa : (blockT W.isT S * diagonal W.d)ᵀ * diagonal W.d =
        diagonal W.d * (blockT W.isT S * diagonal W.d) := by
      rw [transpose_mul, diagonal_transpose, hsym, mul_assoc]
    exact CMEdge.rosati_op P _ hsa hc hne)

/-- **No transcendental class**: the transcendental trace form is positive vacuously. -/
theorem tblock_of_noT (W : FujikiWorld) (h : ∀ a, W.isT a = false) : TBlockPos W := by
  intro S _
  refine ⟨by simp [h], ?_⟩
  rintro ⟨a, b, ha, -⟩
  simp [h a] at ha

/-- **Nonempty instance (G-NONVACUOUS)**: scalar data satisfy every hypothesis of `hodge_of_unitaries`. -/
theorem torus_nonvacuous : (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 = 1 * 1 :=
  hodge_of_unitaries 1 1 ((2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) ((2 / 3 : ℝ) • 1) ((-2 : ℝ) • 1)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply] <;> norm_num) (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply] <;> norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply] <;> norm_num) (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply] <;> norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply] <;> norm_num) (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply] <;> norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply] <;> norm_num) (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply] <;> norm_num)

end GaiMua.Research.StandardConjectures.MotiveTorus
