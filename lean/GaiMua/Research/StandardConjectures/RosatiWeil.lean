import GaiMua.Research.StandardConjectures.AtlasEdges

/-!
# The Rosati edge: positivity on the Frobenius algebra from the Weil numbers (M5, P3.5)

Let `Q` be the cup product on `H²` of a variety over `F_q` (any signature) and `π` the Frobenius: a similitude,
`πᵀ Q π = q² Q`. **Weil polarization**: `π` is semisimple with all eigenvalues of absolute value `q` (Deligne), that is,
in some basis `L`, `π / q` is orthogonal: `(L π L⁻¹)ᵀ (L π L⁻¹) = q² · 1`.

* `rosati_weil` — every nonzero `Q`-self-adjoint element `x = p(π)` of the Frobenius algebra `ℝ[π]` has
  `tr(x²) > 0`. The `Q`-adjoint and the transpose in the basis `L` agree on `ℝ[π]` (both send `π` to `q² π⁻¹`), so
  `tr(x²) = tr(y yᵀ) = Σ yᵢⱼ²` with `y = L x L⁻¹`. This is the positivity of the Rosati involution on the algebra of
  Weil numbers, the step of Weil's proof, without Hodge theory.
* `nogo_commutant` — commuting with `π` is not enough: for `π = q · 1` (all Weil hypotheses hold) the indefinite form
  `diag(1, −1)` has a self-adjoint `b` commuting with `π` with `b² = −1`, so `tr(b²) = −2`. Positivity needs the
  algebraic classes to lie in `ℝ[π]`, not only in the commutant (the exotic configuration of round 6).
* `edge_rosati` (L5 expert / L8 edge) — for a world of `K3^[2]` type: if the endomorphism of `H²` of every algebraic
  class of codimension 2 in `Sym² T` lies in `ℝ[π]`, the transcendental trace form is positive (`TBlockPos`), hence,
  with `edge_glue`, the Hodge-type conjecture in codimension 2. The hypothesis holds when the Frobenius on `T(X)` is
  nonderogatory with no eigenvalue `q` (an algebraic class commutes with `π`; the commutant of a nonderogatory matrix
  is its polynomial algebra; the coefficients are rational because the traces of correspondences are intersection
  numbers, the Künneth projectors being algebraic over finite fields, Katz–Messing) — literature inputs, not proved here.
-/

namespace GaiMua.Research.StandardConjectures.Rosati

open Matrix Polynomial

variable {n : Type} [Fintype n] [DecidableEq n]

theorem aeval_conj (L Li x : Matrix n n ℝ) (h1 : L * Li = 1) (h2 : Li * L = 1) (p : ℝ[X]) :
    aeval (L * x * Li) p = L * aeval x p * Li := by
  have hpow : ∀ k : ℕ, (L * x * Li) ^ k = L * x ^ k * Li := by
    intro k
    induction k with
    | zero => simp [h1]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc L * x ^ k * Li * (L * x * Li) = L * x ^ k * (Li * L) * x * Li := by simp only [mul_assoc]
        _ = L * (x ^ k * x) * Li := by rw [h2, mul_one]; simp only [mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp only [map_add, hp, hr, mul_add, add_mul]
  | monomial k a =>
    simp only [aeval_monomial, ← Algebra.smul_def, hpow, Matrix.smul_mul, Matrix.mul_smul]

theorem aeval_transpose (x : Matrix n n ℝ) (p : ℝ[X]) : (aeval x p)ᵀ = aeval xᵀ p := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp only [map_add, transpose_add, hp, hr]
  | monomial k a => simp only [aeval_monomial, ← Algebra.smul_def, transpose_smul, transpose_pow]

theorem aeval_intertwine (A B C : Matrix n n ℝ) (h : A * C = C * B) (p : ℝ[X]) :
    aeval A p * C = C * aeval B p := by
  have hpow : ∀ k : ℕ, A ^ k * C = C * B ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp only [map_add, add_mul, mul_add, hp, hr]
  | monomial k a =>
    simp only [aeval_monomial, ← Algebra.smul_def, Matrix.smul_mul, Matrix.mul_smul, hpow]

omit [DecidableEq n] in
theorem trace_mul_transpose_pos (y : Matrix n n ℝ) (hy : y ≠ 0) : 0 < trace (y * yᵀ) := by
  have : trace (y * yᵀ) = ∑ i, ∑ j, y i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [this]
  obtain ⟨i, j, hij⟩ : ∃ i j, y i j ≠ 0 := by
    by_contra hc; push Not at hc; exact hy (Matrix.ext hc)
  have hle : y i j ^ 2 ≤ ∑ i, ∑ j, y i j ^ 2 :=
    le_trans (Finset.single_le_sum (f := fun j => y i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun i => ∑ j, y i j ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ i))
  have : 0 < y i j ^ 2 := by positivity
  linarith

/-- The Frobenius of `H²` with the cup product `Q`: invertible, a similitude, with a Weil polarization. -/
structure Frob (n : Type) [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) where
  Qi : Matrix n n ℝ
  hQi : Qi * Q = 1
  π : Matrix n n ℝ
  πi : Matrix n n ℝ
  hπ : π * πi = 1
  hπ' : πi * π = 1
  q2 : ℝ
  sim : πᵀ * Q * π = q2 • Q
  L : Matrix n n ℝ
  Li : Matrix n n ℝ
  hL : L * Li = 1
  hL' : Li * L = 1
  weil : (L * π * Li)ᵀ * (L * π * Li) = q2 • 1

/-- **Positivity on the Frobenius algebra.** -/
theorem rosati_weil {Q : Matrix n n ℝ} (F : Frob n Q) (p : ℝ[X])
    (hsa : (aeval F.π p)ᵀ * Q = Q * aeval F.π p) (h0 : aeval F.π p ≠ 0) :
    0 < trace (aeval F.π p * aeval F.π p) := by
  set x := aeval F.π p with hx
  -- the Q-adjoint of π is q² π⁻¹
  have h1 : F.πᵀ * Q = Q * (F.q2 • F.πi) := by
    calc F.πᵀ * Q = F.πᵀ * Q * (F.π * F.πi) := by rw [F.hπ, mul_one]
      _ = (F.πᵀ * Q * F.π) * F.πi := by simp only [mul_assoc]
      _ = Q * (F.q2 • F.πi) := by rw [F.sim, Matrix.smul_mul, Matrix.mul_smul]
  have h2 : aeval (F.q2 • F.πi) p = x := by
    have e : Q * aeval (F.q2 • F.πi) p = Q * x := by
      rw [← aeval_intertwine _ _ _ h1, ← aeval_transpose, hsa]
    calc aeval (F.q2 • F.πi) p = F.Qi * Q * aeval (F.q2 • F.πi) p := by rw [F.hQi, one_mul]
      _ = F.Qi * Q * x := by rw [mul_assoc, e, ← mul_assoc]
      _ = x := by rw [F.hQi, one_mul]
  -- in the basis L, the transpose of π is q² π⁻¹ as well
  set U := F.L * F.π * F.Li
  set Ui := F.L * F.πi * F.Li
  have hUUi : U * Ui = 1 := by
    calc U * Ui = F.L * F.π * (F.Li * F.L) * F.πi * F.Li := by simp only [U, Ui, mul_assoc]
      _ = 1 := by rw [F.hL', mul_one, mul_assoc F.L, F.hπ, mul_one, F.hL]
  have hUt : Uᵀ = F.q2 • Ui := by
    calc Uᵀ = Uᵀ * (U * Ui) := by rw [hUUi, mul_one]
      _ = (Uᵀ * U) * Ui := (Matrix.mul_assoc _ _ _).symm
      _ = F.q2 • Ui := by rw [F.weil, Matrix.smul_mul, one_mul]
  set y := F.L * x * F.Li
  have hy : y = aeval U p := by rw [aeval_conj _ _ _ F.hL F.hL']
  have hyt : yᵀ = y := by
    rw [hy, aeval_transpose, hUt]
    have : F.q2 • Ui = F.L * (F.q2 • F.πi) * F.Li := by
      simp only [Ui, Matrix.smul_mul, Matrix.mul_smul]
    rw [this, aeval_conj _ _ _ F.hL F.hL', h2]
    exact hy
  have hy0 : y ≠ 0 := by
    intro h
    apply h0
    calc x = F.Li * F.L * x * (F.Li * F.L) := by rw [F.hL', one_mul, mul_one]
      _ = F.Li * y * F.L := by simp only [y, mul_assoc]
      _ = 0 := by rw [h]; simp
  have htr : trace (x * x) = trace (y * yᵀ) := by
    rw [hyt]
    calc trace (x * x) = trace (x * x * (F.Li * F.L)) := by rw [F.hL', mul_one]
      _ = trace (F.L * (x * x * F.Li)) := by rw [← mul_assoc, trace_mul_comm]
      _ = trace (y * y) := by
        congr 1
        calc F.L * (x * x * F.Li) = F.L * x * (F.Li * F.L) * x * F.Li := by
              rw [F.hL', mul_one]; simp only [mul_assoc]
          _ = y * y := by simp only [y, mul_assoc]
  rw [htr]
  exact trace_mul_transpose_pos y hy0

/-- The classes whose endomorphism lies in the Frobenius algebra. -/
def AlgFrob {Q : Matrix n n ℝ} (F : Frob n Q) (R' : Matrix n n ℝ) : Prop :=
  R'ᵀ = R' ∧ ∃ p : ℝ[X], R' * Q = aeval F.π p

/-- **Edge (Rosati)**: the far-side positivity for classes in the Frobenius algebra. -/
theorem ttpos_rosati {Q : Matrix n n ℝ} (hQ : Qᵀ = Q) (F : Frob n Q) :
    GaiMua.Research.StandardConjectures.Atlas.TTPos Q (AlgFrob F) := by
  rintro R' ⟨hsym, p, hp⟩ h0
  have hQQi : Q * F.Qi = 1 := mul_eq_one_comm.mp F.hQi
  have hx0 : aeval F.π p ≠ 0 := by
    intro h
    apply h0
    calc R' = R' * Q * F.Qi := by rw [mul_assoc, hQQi, mul_one]
      _ = 0 := by rw [hp, h, zero_mul]
  have hsa : (aeval F.π p)ᵀ * Q = Q * aeval F.π p := by
    rw [← hp, transpose_mul, hQ, hsym, mul_assoc]
  rw [hp]
  exact rosati_weil F p hsa hx0

/-! ## The no-go: the commutant is not enough -/

/-- `π = 2 · 1` on `ℝ²` with the form `diag(1, −1)`: a Frobenius with every hypothesis of `Frob`. -/
noncomputable def frob2 : Frob (Fin 2) (diagonal ![1, -1]) where
  Qi := diagonal ![1, -1]
  hQi := by rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  π := (2 : ℝ) • 1
  πi := (1 / 2 : ℝ) • 1
  hπ := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
  hπ' := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
  q2 := 4
  sim := by
    rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, one_mul, mul_one,
      smul_smul]
    norm_num
  L := 1
  Li := 1
  hL := by simp
  hL' := by simp
  weil := by
    rw [mul_one, one_mul, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
    norm_num

/-- The exotic class: `b = [[0, 1], [−1, 0]]`. -/
def bExotic : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- **No-go (certified obstruction to the commutant stand-in).** `b` is self-adjoint for `diag(1, −1)`, commutes with
the Frobenius, and has `tr(b²) = −2 < 0`: positivity on algebraic classes does not follow from the Weil polarization
and commuting with Frobenius; it needs the classes in `ℝ[π]`. -/
theorem nogo_commutant :
    bExoticᵀ * diagonal ![1, -1] = diagonal ![1, -1] * bExotic ∧ bExotic * frob2.π = frob2.π * bExotic ∧
      trace (bExotic * bExotic) < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [bExotic, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [frob2]
  · simp [bExotic, Matrix.trace, Fin.sum_univ_two]

/-! ## The edge on worlds of `K3^[2]` type -/

open GaiMua.Research.StandardConjectures.Atlas GaiMua.Research.StandardConjectures.Fujiki

/-- The projector to the transcendental coordinates. -/
def projT (W : FujikiWorld) : Matrix (Fin (W.k + 1)) (Fin (W.k + 1)) ℝ :=
  diagonal fun a => if W.isT a = true then 1 else 0

theorem projT_block (W : FujikiWorld) (S : Fin (W.k + 1) → Fin (W.k + 1) → ℝ) :
    projT W * blockT W.isT S * (projT W)ᵀ = blockT W.isT S := by
  ext a b
  simp only [projT, diagonal_transpose, mul_diagonal, diagonal_mul]
  by_cases ha : W.isT a = true <;> by_cases hb : W.isT b = true <;> simp [ha, hb, blockT]

/-- **The self-bridge**: every world of `K3^[2]` type bridges to its own `H²` with the full form. -/
def selfBridge (W : FujikiWorld) : IsoBridge W (Fin (W.k + 1)) where
  θ := projT W
  qS := diagonal W.d
  AlgS := fun R' => ∃ S, AlgClass W S ∧ R' = blockT W.isT S
  iso := by
    simp only [projT, diagonal_transpose, diagonal_mul_diagonal, formT]
    congr 1
    funext a
    by_cases ha : W.isT a = true <;> simp [ha]
  maps := fun S hS => ⟨S, hS, projT_block W S⟩
  inj := fun S _ h => by rw [projT_block] at h; exact h

/-- **Edge (Rosati) on a world of `K3^[2]` type.** If the endomorphism `blockT S · Q` of every algebraic class of
codimension 2 lies in the Frobenius algebra, the transcendental trace form is positive. -/
theorem edge_rosati (W : FujikiWorld) (F : Frob (Fin (W.k + 1)) (diagonal W.d))
    (hAlg : ∀ S, AlgClass W S → ∃ p : ℝ[X], blockT W.isT S * diagonal W.d = aeval F.π p) : TBlockPos W :=
  edge_iso W (selfBridge W) (by
    rintro R' ⟨S, hS, rfl⟩ h0
    have hsym : (blockT W.isT S)ᵀ = blockT W.isT S := by
      ext a b
      simp only [transpose_apply, blockT, hS.1 b a]
      by_cases ha : W.isT a = true <;> by_cases hb : W.isT b = true <;> simp [ha, hb]
    exact ttpos_rosati (by simp) F (blockT W.isT S) ⟨hsym, hAlg S hS⟩ h0)

/-- **Nonempty instance (G-NONVACUOUS)**: the hypotheses of `ttpos_rosati` hold for `frob2` (an indefinite form) and
a nonzero class: `diag(1, −1)`, whose endomorphism is `1 ∈ ℝ[π]`. -/
theorem rosati_nonvacuous : AlgFrob frob2 (diagonal ![1, -1]) ∧ (diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 :=
  ⟨⟨by simp, ⟨1, by rw [diagonal_mul_diagonal, map_one]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩⟩,
    fun h => by have := congrFun (congrFun h 0) 0; simp at this⟩

end GaiMua.Research.StandardConjectures.Rosati
