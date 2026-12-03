import GaiMua.Research.StandardConjectures.MotiveTorus
import Mathlib.Analysis.Matrix.Order

/-!
# Motive blocks: gluing positivity over a block cover, the polarizing central element, products, rank two (M5, P3.9)

* `hodge_of_blocks` (P4.4, the L0 block site in the kernel) — if `φ` commutes with a complete family of orthogonal
  idempotents `eᵢ` (for example the Frobenius-isotypic projectors, polynomials in `π`) and every nonzero block `eᵢ φ`
  has `tr((eᵢ φ)²) > 0`, then `tr(φ²) > 0` for `φ ≠ 0`. Per-block experts glue to the whole motive.
* `center_polarization` (U5, the motive structure found by the engine) — if some element `C = p(π)` of the Frobenius
  algebra has `Q C = Lᵀ L` positive (a *polarizing central element*), every `Q`-self-adjoint `φ` commuting with `π`
  has `tr(φ²) > 0`. On a Frobenius-isotypic block such an element exists exactly when `Q` is definite on each real
  isotypic piece (the hermitian form of the block is definite at every real place; the engine decides it on data,
  `gaimua.discover.motive`); on an indefinite piece `Rosati.nogo_commutant` gives the negative class.
* `edge_center` — the same as an edge on worlds of `K3^[2]` type (through `CMEdge.edge_cm`).
* `kron_sign_posDef` (P3.1, products) — if `ε₁ A` and `ε₂ B` are positive definite (`εᵢ = ±1`, the Hodge-type signs
  of the factors), `ε₁ ε₂ (A ⊗ B)` is positive definite: the tensor-product block of two blocks of known sign.
* `remark92`, `cor95`, `ancona_rank2` (P4.1, the algebraic core of Ancona's rank-two theorem, *Standard conjectures
  for abelian fourfolds*, §9) — for diagonal rank-two forms over `ℚ`: definiteness through the discriminant and the
  real Hilbert symbol, and the local–global sign algebra: if the forms agree at every finite place other than `p`
  and satisfy the product formula (Serre, a literature input), the algebraic form is positive definite exactly when
  the Betti form is positive definite and the two agree at `p` (the `p`-adic comparison, Ancona §10–13, a literature
  input).
-/

namespace GaiMua.Research.StandardConjectures.MotiveBlocks

open Matrix Polynomial

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **Gluing positivity over a block cover.** -/
theorem hodge_of_blocks {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → Matrix n n ℝ) (hsum : ∑ i, e i = 1)
    (horth : ∀ i j, i ≠ j → e i * e j = 0) (φ : Matrix n n ℝ) (hc : ∀ i, φ * e i = e i * φ)
    (hblock : ∀ i, e i * φ ≠ 0 → 0 < trace (e i * φ * (e i * φ))) (h0 : φ ≠ 0) : 0 < trace (φ * φ) := by
  have hφ : φ = ∑ i, e i * φ := by rw [← Finset.sum_mul, hsum, one_mul]
  have hcross : ∀ i j, i ≠ j → trace (e i * φ * (e j * φ)) = 0 := by
    intro i j hij
    have : e i * φ * (e j * φ) = e i * e j * (φ * φ) := by
      calc e i * φ * (e j * φ) = e i * (φ * e j) * φ := by simp only [mul_assoc]
        _ = e i * (e j * φ) * φ := by rw [hc j]
        _ = e i * e j * (φ * φ) := by simp only [mul_assoc]
    rw [this, horth i j hij, zero_mul, trace_zero]
  have hsplit : trace (φ * φ) = ∑ i, trace (e i * φ * (e i * φ)) := by
    conv_lhs => rw [hφ]
    rw [Finset.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, trace_sum]
    rw [Finset.sum_eq_single i (fun j _ hji => hcross i j (Ne.symm hji)) (by simp)]
  obtain ⟨i, hi⟩ : ∃ i, e i * φ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply h0
    rw [hφ]
    exact Finset.sum_eq_zero fun i _ => hcon i
  rw [hsplit]
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ trace (e j * φ * (e j * φ)) := by
    intro j _
    by_cases hz : e j * φ = 0
    · rw [hz, zero_mul, trace_zero]
    · exact (hblock j hz).le
  exact lt_of_lt_of_le (hblock i hi) (Finset.single_le_sum hnn (Finset.mem_univ i))

/-- **The polarizing central element.** -/
theorem center_polarization (Q π L Li : Matrix n n ℝ) (p : ℝ[X]) (hL : L * Li = 1) (hL' : Li * L = 1)
    (hgram : Lᵀ * L = Q * aeval π p) (φ : Matrix n n ℝ) (hsa : φᵀ * Q = Q * φ) (hc : φ * π = π * φ)
    (h0 : φ ≠ 0) : 0 < trace (φ * φ) := by
  let P : CMEdge.PosOp Q := ⟨aeval π p, L, Li, hL, hL', hgram⟩
  have hcomm : φ * aeval π p = aeval π p * φ :=
    (Rosati.aeval_intertwine π π φ hc.symm p).symm
  exact CMEdge.rosati_op P φ hsa hcomm h0

open GaiMua.Research.StandardConjectures.Atlas GaiMua.Research.StandardConjectures.Fujiki in
/-- **Edge (polarizing central element) on a world of `K3^[2]` type.** If some `C = p(π)` in the Frobenius algebra
is a positive operator for the cup product and the algebraic classes commute with `π` (Galois invariance), the
transcendental trace form is positive. -/
theorem edge_center (W : FujikiWorld) (Fr : Rosati.Frob (Fin (W.k + 1)) (diagonal W.d)) (p : ℝ[X])
    (L Li : Matrix (Fin (W.k + 1)) (Fin (W.k + 1)) ℝ) (hL : L * Li = 1) (hL' : Li * L = 1)
    (hgram : Lᵀ * L = diagonal W.d * aeval Fr.π p)
    (hcomm : ∀ S, AlgClass W S → blockT W.isT S * diagonal W.d * Fr.π = Fr.π * (blockT W.isT S * diagonal W.d)) :
    TBlockPos W :=
  CMEdge.edge_cm W ⟨aeval Fr.π p, L, Li, hL, hL', hgram⟩ fun S hS =>
    (Rosati.aeval_intertwine Fr.π Fr.π _ (hcomm S hS).symm p).symm

omit [DecidableEq n] in
/-- **Products: the sign rule for the tensor-product block.** -/
theorem kron_sign_posDef {m : Type} [Fintype m] (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε₁ ε₂ : ℝ)
    (hA : (ε₁ • A).PosDef) (hB : (ε₂ • B).PosDef) : ((ε₁ * ε₂) • kroneckerMap (· * ·) A B).PosDef := by
  have h := Matrix.PosDef.kronecker hA hB
  have e : kroneckerMap (· * ·) (ε₁ • A) (ε₂ • B) = (ε₁ * ε₂) • kroneckerMap (· * ·) A B := by
    ext i j
    rw [Matrix.smul_apply, kroneckerMap_apply, kroneckerMap_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [← e]
  exact h

/-! ## The algebraic core of Ancona's rank-two theorem -/

/-- The real Hilbert symbol of the diagonal form `a x² + b y²`. -/
def epsR (a b : ℚ) : ℤ := if a < 0 ∧ b < 0 then -1 else 1

/-- **Remark 9.2 (Ancona)** for diagonal forms: positive definite iff the discriminant is positive and the real
Hilbert symbol is `+1`. -/
theorem remark92 (a b : ℚ) (ha : a ≠ 0) (_hb : b ≠ 0) : (0 < a ∧ 0 < b) ↔ (0 < a * b ∧ epsR a b = 1) := by
  unfold epsR
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨mul_pos h1 h2, ?_⟩
    rw [ite_eq_right_iff.mpr (fun h => absurd h.1 (not_lt.mpr h1.le))]
  · rintro ⟨hd, he⟩
    by_cases hn : a < 0 ∧ b < 0
    · simp only [hn, and_self, ite_true] at he; norm_num at he
    · rcases lt_or_gt_of_ne ha with h1 | h1
      · have : b < 0 := by
          by_contra hb'
          push Not at hb'
          have := mul_nonpos_of_nonpos_of_nonneg h1.le hb'
          linarith
        exact absurd ⟨h1, this⟩ hn
      · refine ⟨h1, ?_⟩
        by_contra hb'
        push Not at hb'
        have := mul_nonpos_of_nonneg_of_nonpos h1.le hb'
        linarith

theorem epsR_cases (a b : ℚ) : epsR a b = 1 ∨ epsR a b = -1 := by
  unfold epsR; split_ifs <;> simp

/-- **Corollary 9.5 (Ancona), the sign algebra.** `S` holds the finite places where a symbol may be `−1`, `p ∈ S`;
the finite Hilbert symbols `e₁`, `e₂` of the algebraic and the Betti form agree off `p`; both satisfy the product
formula. Then the algebraic form is positive definite iff (agreement at `p` ⇔ the Betti form is positive definite). -/
theorem cor95 (S : Finset ℕ) (p : ℕ) (hp : p ∈ S) (a₁ b₁ a₂ b₂ : ℚ) (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0)
    (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0) (hd₁ : 0 < a₁ * b₁) (hd₂ : 0 < a₂ * b₂) (e₁ e₂ : ℕ → ℤ)
    (he₁ : ∀ v, e₁ v = 1 ∨ e₁ v = -1) (he₂ : ∀ v, e₂ v = 1 ∨ e₂ v = -1)
    (prod₁ : epsR a₁ b₁ * ∏ v ∈ S, e₁ v = 1) (prod₂ : epsR a₂ b₂ * ∏ v ∈ S, e₂ v = 1)
    (hagree : ∀ v ∈ S, v ≠ p → e₁ v = e₂ v) :
    (0 < a₁ ∧ 0 < b₁) ↔ ((e₁ p = e₂ p) ↔ (0 < a₂ ∧ 0 < b₂)) := by
  have hrest : ∏ v ∈ S.erase p, e₁ v = ∏ v ∈ S.erase p, e₂ v :=
    Finset.prod_congr rfl fun v hv => hagree v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
  rw [← Finset.mul_prod_erase S _ hp] at prod₁ prod₂
  rw [hrest] at prod₁
  have hP : (∏ v ∈ S.erase p, e₂ v) = 1 ∨ (∏ v ∈ S.erase p, e₂ v) = -1 := by
    induction (S.erase p) using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.prod_insert hx]
      rcases he₂ x with h | h <;> rcases ih with h' | h' <;> simp [h, h']
  rw [remark92 a₁ b₁ ha₁ hb₁, remark92 a₂ b₂ ha₂ hb₂]
  simp only [hd₁, hd₂, true_and]
  rcases epsR_cases a₁ b₁ with r₁ | r₁ <;> rcases epsR_cases a₂ b₂ with r₂ | r₂ <;>
    rcases he₁ p with s₁ | s₁ <;> rcases he₂ p with s₂ | s₂ <;> rcases hP with t | t <;>
    simp_all

/-- **Ancona's rank-two step**: the Betti form is positive definite (Hodge–Riemann on the lifting) and the forms
agree at `p` (the `p`-adic comparison): the form on algebraic classes is positive definite. -/
theorem ancona_rank2 (S : Finset ℕ) (p : ℕ) (hp : p ∈ S) (a₁ b₁ a₂ b₂ : ℚ) (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0)
    (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0) (hd₁ : 0 < a₁ * b₁) (hd₂ : 0 < a₂ * b₂) (e₁ e₂ : ℕ → ℤ)
    (he₁ : ∀ v, e₁ v = 1 ∨ e₁ v = -1) (he₂ : ∀ v, e₂ v = 1 ∨ e₂ v = -1)
    (prod₁ : epsR a₁ b₁ * ∏ v ∈ S, e₁ v = 1) (prod₂ : epsR a₂ b₂ * ∏ v ∈ S, e₂ v = 1)
    (hagree : ∀ v ∈ S, v ≠ p → e₁ v = e₂ v) (hB : 0 < a₂ ∧ 0 < b₂) (hpadic : e₁ p = e₂ p) :
    0 < a₁ ∧ 0 < b₁ :=
  (cor95 S p hp a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hd₁ hd₂ e₁ e₂ he₁ he₂ prod₁ prod₂ hagree).2
    ⟨fun _ => hB, fun _ => hpadic⟩

/-! ## Nonempty instances (G-NONVACUOUS) -/

/-- `hodge_of_blocks` with the two coordinate projectors of `ℝ²` and `φ = 1`. -/
theorem blocks_nonvacuous : 0 < trace ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 1) :=
  hodge_of_blocks (ι := Fin 2) (fun i => Matrix.diagonal fun j => if j = i then 1 else 0)
    (by ext a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two])
    (by intro i j hij; ext a b; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
          simp_all)
    1 (by intro i; simp)
    (by intro i _; fin_cases i <;> simp [Matrix.trace, Matrix.diagonal_mul_diagonal])
    one_ne_zero

/-- `ancona_rank2` on `x² + y²` against itself, with no finite place where a symbol is `−1` except `p = 2`. -/
theorem ancona_nonvacuous : (0 : ℚ) < 1 ∧ (0 : ℚ) < 1 :=
  ancona_rank2 {2} 2 (by simp) 1 1 1 1 one_ne_zero one_ne_zero one_ne_zero one_ne_zero (by norm_num) (by norm_num)
    (fun _ => 1) (fun _ => 1) (fun _ => Or.inl rfl) (fun _ => Or.inl rfl) (by simp [epsR]) (by simp [epsR])
    (fun _ _ _ => rfl) ⟨by norm_num, by norm_num⟩ rfl

end GaiMua.Research.StandardConjectures.MotiveBlocks
