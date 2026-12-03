import GaiMua.Research.StandardConjectures.LatticeK3n
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Complex.Basic

/-!
# The hermitian block law (M5, P4.3; the engine's law of P3.9 M4, proved at one real place)

A Frobenius-isotypic block of algebraic classes is a module over a CM field `E` with a hermitian form `h`; at a real
place `v` of the totally real subfield it becomes `ℂ^{p+q}` with `h_v = diag(1_p, −1_q)`. The self-adjoint part of
the commutant (the algebraic classes of the block, after `⊗ ℝ`) is `{X = [[A, B], [−Bᴴ, D]] : Aᴴ = A, Dᴴ = D}`.

* `block_trace` — **`Re tr(X²) = ‖A‖² + ‖D‖² − 2‖B‖²`** (Frobenius norms). The negative index of the trace form is
  therefore `2pq` at each place (the real dimension of `B`): the engine's law `s₋ = 2 Σ_v p_v q_v`.
* `block_law` — **the trace form is positive on every nonzero self-adjoint element iff `p = 0` or `q = 0`**: a block
  carries a positive structure exactly when its hermitian form is definite at the place. With `MotiveBlocks.
  hodge_of_blocks` this is the blockwise form of the Hodge-type condition: positivity on algebraic classes holds iff
  every isotypic block is definite at every real place.

Local data (finite places) determine a hermitian form only up to its real signatures with the parity constraint of
the product formula (Landherr), so for `r ≥ 2` real places, or rank `m ≥ 3`, they cannot decide the condition — the
exact wall the archimedean input has to cross (engine table, P3.9 M4).
-/

namespace GaiMua.Research.StandardConjectures.HermitianBlock

open Matrix ComplexConjugate

variable {p q : ℕ}

/-- The Frobenius norm squared. -/
noncomputable def fro {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (M i j)

theorem re_trace_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    (trace (M * Mᴴ)).re = fro M := by
  unfold trace diag fro
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, show star (M i j) = conj (M i j) from rfl, Complex.mul_conj]
  simp

theorem trace_blocks {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D : Matrix n n ℂ) : trace (fromBlocks A B C D) = trace A + trace D := by
  simp only [trace, diag, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂]

theorem fro_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : 0 ≤ fro M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem fro_pos {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) (h : M ≠ 0) : 0 < fro M := by
  obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra hc; push Not at hc; exact h (Matrix.ext hc)
  have hle : Complex.normSq (M i j) ≤ fro M :=
    le_trans (Finset.single_le_sum (f := fun j => Complex.normSq (M i j)) (fun _ _ => Complex.normSq_nonneg _)
      (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun i => ∑ j, Complex.normSq (M i j))
        (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i))
  exact lt_of_lt_of_le (Complex.normSq_pos.mpr hij) hle

/-- **The block trace law.** -/
theorem block_trace (A : Matrix (Fin p) (Fin p) ℂ) (B : Matrix (Fin p) (Fin q) ℂ) (D : Matrix (Fin q) (Fin q) ℂ)
    (hA : Aᴴ = A) (hD : Dᴴ = D) :
    (trace (fromBlocks A B (-Bᴴ) D * fromBlocks A B (-Bᴴ) D)).re = fro A + fro D - 2 * fro B := by
  rw [fromBlocks_multiply, trace_blocks]
  have e1 : trace (A * A + B * -Bᴴ) = trace (A * Aᴴ) - trace (B * Bᴴ) := by
    rw [hA, Matrix.mul_neg, trace_add, trace_neg, sub_eq_add_neg]
  have e2 : trace (-Bᴴ * B + D * D) = trace (D * Dᴴ) - trace (B * Bᴴ) := by
    rw [hD, Matrix.neg_mul, trace_add, trace_neg, trace_mul_comm Bᴴ B]
    ring
  rw [e1, e2, Complex.add_re, Complex.sub_re, Complex.sub_re, re_trace_mul_conjTranspose,
    re_trace_mul_conjTranspose, re_trace_mul_conjTranspose]
  ring

/-- An indefinite place gives a negative class. -/
theorem neg_of_indefinite (hp : 0 < p) (hq : 0 < q) :
    ∃ B : Matrix (Fin p) (Fin q) ℂ, fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ) B (-Bᴴ) 0 ≠ 0 ∧
      (trace (fromBlocks 0 B (-Bᴴ) 0 * fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ) B (-Bᴴ) 0)).re < 0 := by
  let B : Matrix (Fin p) (Fin q) ℂ := fun i j => if i = ⟨0, hp⟩ ∧ j = ⟨0, hq⟩ then 1 else 0
  have hB : B ≠ 0 := fun h => by
    have := congrFun (congrFun h ⟨0, hp⟩) ⟨0, hq⟩
    simp [B] at this
  refine ⟨B, fun h => hB ?_, ?_⟩
  · ext i j
    have := congrFun (congrFun h (Sum.inl i)) (Sum.inr j)
    simpa using this
  · rw [block_trace 0 B 0 (by simp) (by simp)]
    have h1 : fro (0 : Matrix (Fin p) (Fin p) ℂ) = 0 := by simp [fro]
    have h2 : fro (0 : Matrix (Fin q) (Fin q) ℂ) = 0 := by simp [fro]
    rw [h1, h2]
    have := fro_pos B hB
    linarith

/-- **The hermitian block law**: the trace form is positive on every nonzero self-adjoint element of the block iff
the place is definite (`p = 0` or `q = 0`). -/
theorem block_law :
    (∀ (A : Matrix (Fin p) (Fin p) ℂ) (B : Matrix (Fin p) (Fin q) ℂ) (D : Matrix (Fin q) (Fin q) ℂ),
      Aᴴ = A → Dᴴ = D → fromBlocks A B (-Bᴴ) D ≠ 0 →
        0 < (trace (fromBlocks A B (-Bᴴ) D * fromBlocks A B (-Bᴴ) D)).re) ↔ (p = 0 ∨ q = 0) := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨B, hB0, hneg⟩ := neg_of_indefinite (Nat.pos_of_ne_zero hc.1) (Nat.pos_of_ne_zero hc.2)
    have := h 0 B 0 (by simp) (by simp) hB0
    linarith
  · intro hpq A B D hA hD h0
    rw [block_trace A B D hA hD]
    have hB : B = 0 := by
      ext i j
      rcases hpq with rfl | rfl
      · exact i.elim0
      · exact j.elim0
    rw [hB]
    have hfB : fro (0 : Matrix (Fin p) (Fin q) ℂ) = 0 := by simp [fro]
    rw [hfB]
    have hAD : A ≠ 0 ∨ D ≠ 0 := by
      by_contra hc
      push Not at hc
      apply h0
      rw [hc.1, hc.2, hB]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp
    rcases hAD with hA0 | hD0
    · have := fro_pos A hA0; have := fro_nonneg D; linarith
    · have := fro_pos D hD0; have := fro_nonneg A; linarith

/-- **Nonempty instance (G-NONVACUOUS)**: the definite place `(p, q) = (1, 0)` satisfies the law. -/
theorem block_nonvacuous : (1 : ℕ) = 0 ∨ (0 : ℕ) = 0 := Or.inr rfl

end GaiMua.Research.StandardConjectures.HermitianBlock
