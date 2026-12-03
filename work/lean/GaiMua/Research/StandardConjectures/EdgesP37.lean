import GaiMua.Research.StandardConjectures.RosatiWeil
import GaiMua.Research.StandardConjectures.Window
import GaiMua.Research.StandardConjectures.Kleiman
import GaiMua.Research.StandardConjectures.Models

/-!
# Three edges of round P3.7: the window, the positive operator (CM), and B along specialization and realization

* **Window edge** (`WindowEdge.edge_window`, L5): the transcendental trace form on the span `M` of the algebraic
  classes is nondegenerate, positive on a subspace `W₀` (for example the classes in the Frobenius algebra, positive by
  `Rosati.rosati_weil`) of codimension at most 3 in `M`, and its negative index is divisible by 4 (Ancona–Marmora for
  varieties with a CM lifting, a literature input). Then `TBlockPos`, by `Window.window_posDef`.
* **Positive-operator edge** (`CMEdge.rosati_op`, `CMEdge.edge_cm`, L8): if a nonzero `Q`-self-adjoint `φ` commutes
  with an operator `C` such that `Q C = Lᵀ L` is a Gram matrix (positive definite), then `tr(φ²) > 0`. On a lifting
  with complex multiplication `C` is the Weil operator of the lifted Hodge structure (Hodge–Riemann makes `Q C`
  positive) and the algebraic classes that lift to Hodge classes commute with it: this is the mechanism of
  Ito–Ito–Koshikawa (Rosati positivity through a CM lifting), stated as an edge whose premise is the commuting.
  `Rosati.nogo_commutant` shows the premise cannot be weakened to "commutes with Frobenius".
* **B along specialization** (`SpecB.b_of_specialization`, L8, existential): B on a lifting gives B on the special
  fibre, the algebraic classes of the lifting specializing to algebraic classes (Fulton, Ch. 20) and the cohomologies
  being identified compatibly with `h` and `L` (smooth proper base change). Positivity is not carried (L6).
* **B by realization** (`SpecB.b_of_realization`): an algebraic operator completing `(h, L)` to an `sl₂`-triple is `Λ`
  (`lambda_unique`), so B holds — the shape of Markman's proof by Fourier–Mukai kernels of positive rank.
* **B along a deformation** (`SpecB.b_of_deformation`): if the parallel transport of `Λ` is algebraic on the deformed
  member (semiregularity of a realizing object: Bloch 1972, Buchweitz–Flenner 2003, a literature input), B holds there.
-/

namespace GaiMua.Research.StandardConjectures

namespace WindowEdge

open Matrix Finset QuadraticMap GaiMua.Research.StandardConjectures.Atlas GaiMua.Research.StandardConjectures.Fujiki

variable (W : FujikiWorld)

/-- Pairs of coordinates of `H²`. -/
abbrev Idx (W : FujikiWorld) := Fin (W.k + 1) × Fin (W.k + 1)

/-- The weights of the transcendental trace form. -/
def tw : Idx W → ℝ := fun p => if W.isT p.1 = true ∧ W.isT p.2 = true then W.d p.1 * W.d p.2 else 0

/-- The transcendental trace form as a quadratic form on coefficient vectors. -/
noncomputable def Qt : QuadraticForm ℝ (Idx W → ℝ) := QuadraticMap.weightedSumSquares ℝ (tw W)

/-- A class as a coefficient vector. -/
def vec (S : Fin (W.k + 1) → Fin (W.k + 1) → ℝ) : Idx W → ℝ := fun p => S p.1 p.2

theorem Qt_block (S : Fin (W.k + 1) → Fin (W.k + 1) → ℝ) : Qt W (vec W (blockT W.isT S)) =
    ∑ a, ∑ b, (if W.isT a = true ∧ W.isT b = true then W.d a * W.d b * S a b ^ 2 else 0) := by
  rw [Qt, QuadraticMap.weightedSumSquares_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [tw, vec, blockT, smul_eq_mul]
  split_ifs <;> ring

/-- **The window datum**: the span of the algebraic classes, a positive subspace of codimension at most 3, the
nondegeneracy and the negative index modulo 4. -/
structure TWindow (W : FujikiWorld) where
  M : Submodule ℝ (Idx W → ℝ)
  mem : ∀ S, AlgClass W S → vec W (blockT W.isT S) ∈ M
  W0 : Submodule ℝ M
  pos0 : ∀ x ∈ W0, x ≠ 0 → 0 < (Qt W).comp M.subtype x
  rad : ((Qt W).comp M.subtype).radical = ⊥
  codim : Module.finrank ℝ M ≤ Module.finrank ℝ W0 + 3
  four : 4 ∣ sigNeg ((Qt W).comp M.subtype)

/-- **Edge (window).** -/
theorem edge_window (h : TWindow W) : TBlockPos W := by
  have hP := Window.window_posDef ((Qt W).comp h.M.subtype) h.rad h.W0 h.pos0 h.codim h.four
  intro S hS
  have hx := h.mem S hS
  have hval := Qt_block W S
  refine ⟨?_, ?_⟩
  · by_cases hz : (⟨_, hx⟩ : h.M) = 0
    · have h1 : vec W (blockT W.isT S) = 0 := by simpa using congrArg Subtype.val hz
      rw [← hval, h1]
      simp
    · rw [← hval]
      exact (hP _ hz).le
  · rintro ⟨a, b, ha, hb, hab⟩
    have hz : (⟨_, hx⟩ : h.M) ≠ 0 := by
      intro h0
      have h1 : vec W (blockT W.isT S) = 0 := by simpa using congrArg Subtype.val h0
      have := congrFun h1 (a, b)
      simp only [vec, blockT, ha, hb, and_self, ite_true, Pi.zero_apply] at this
      exact hab this
    rw [← hval]
    exact hP _ hz

end WindowEdge

namespace CMEdge

open Matrix GaiMua.Research.StandardConjectures.Atlas GaiMua.Research.StandardConjectures.Fujiki

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A positive operator for `Q`: `Q C = Lᵀ L` with `L` invertible (on a CM lifting: the Weil operator). -/
structure PosOp (Q : Matrix n n ℝ) where
  C : Matrix n n ℝ
  L : Matrix n n ℝ
  Li : Matrix n n ℝ
  hL : L * Li = 1
  hL' : Li * L = 1
  gram : Lᵀ * L = Q * C

/-- **Positivity through a positive operator.** -/
theorem rosati_op {Q : Matrix n n ℝ} (P : PosOp Q) (φ : Matrix n n ℝ) (hsa : φᵀ * Q = Q * φ)
    (hc : φ * P.C = P.C * φ) (h0 : φ ≠ 0) : 0 < trace (φ * φ) := by
  set y := P.L * φ * P.Li with hy
  have hG : φᵀ * (P.Lᵀ * P.L) = (P.Lᵀ * P.L) * φ := by
    rw [P.gram, ← mul_assoc, hsa, mul_assoc, hc, ← mul_assoc]
  have hLt : P.Liᵀ * P.Lᵀ = 1 := by rw [← transpose_mul, P.hL, transpose_one]
  have hyt : yᵀ = y := by
    calc yᵀ = P.Liᵀ * φᵀ * P.Lᵀ := by simp only [hy, transpose_mul, mul_assoc]
      _ = P.Liᵀ * φᵀ * P.Lᵀ * (P.L * P.Li) := by rw [P.hL, mul_one]
      _ = P.Liᵀ * (φᵀ * (P.Lᵀ * P.L)) * P.Li := by simp only [mul_assoc]
      _ = P.Liᵀ * ((P.Lᵀ * P.L) * φ) * P.Li := by rw [hG]
      _ = (P.Liᵀ * P.Lᵀ) * (P.L * φ * P.Li) := by simp only [mul_assoc]
      _ = y := by rw [hLt, one_mul]
  have hy0 : y ≠ 0 := by
    intro h
    apply h0
    calc φ = P.Li * P.L * φ * (P.Li * P.L) := by rw [P.hL', one_mul, mul_one]
      _ = P.Li * y * P.L := by simp only [hy, mul_assoc]
      _ = 0 := by rw [h, mul_zero, zero_mul]
  have htr : trace (φ * φ) = trace (y * yᵀ) := by
    rw [hyt]
    have : y * y = P.L * (φ * φ) * P.Li := by
      calc y * y = P.L * φ * (P.Li * P.L) * φ * P.Li := by simp only [hy, mul_assoc]
        _ = P.L * (φ * φ) * P.Li := by rw [P.hL', mul_one]; simp only [mul_assoc]
    rw [this, trace_mul_cycle, P.hL', one_mul]
  rw [htr]
  exact Rosati.trace_mul_transpose_pos y hy0

/-- **Edge (positive operator / CM lifting) on a world of `K3^[2]` type.** -/
theorem edge_cm (W : FujikiWorld) (P : PosOp (diagonal W.d))
    (hc : ∀ S, AlgClass W S →
      blockT W.isT S * diagonal W.d * P.C = P.C * (blockT W.isT S * diagonal W.d)) : TBlockPos W :=
  edge_iso W (Rosati.selfBridge W) (by
    rintro R' ⟨S, hS, rfl⟩ h0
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
    have hsa : (blockT W.isT S * diagonal W.d)ᵀ * diagonal W.d = diagonal W.d * (blockT W.isT S * diagonal W.d) := by
      rw [transpose_mul, diagonal_transpose, hsym, mul_assoc]
    exact rosati_op P _ hsa (hc S hS) hne)

end CMEdge

namespace SpecB

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [CharZero K]

/-- **B descends along a specialization.** `sp` identifies the cohomology of the lifting `Y` with that of the special
fibre `X`, compatibly with `h` and `L`, and specializes algebraic classes to algebraic classes. -/
theorem b_of_specialization (X Y : LWorld K) (sp : Y.H ≃ₗ[K] X.H)
    (halg : ∀ u ∈ Y.Alg, (sp : Y.H →ₗ[K] X.H) ∘ₗ u ∘ₗ (sp.symm : X.H →ₗ[K] Y.H) ∈ X.Alg)
    (hh : (sp.symm : X.H →ₗ[K] Y.H) ∘ₗ X.h = Y.h ∘ₗ (sp.symm : X.H →ₗ[K] Y.H))
    (hL : (sp.symm : X.H →ₗ[K] Y.H) ∘ₗ X.L = Y.L ∘ₗ (sp.symm : X.H →ₗ[K] Y.H)) (hY : Y.B) : X.B := by
  have hid : (sp : Y.H →ₗ[K] X.H) ∘ₗ (sp.symm : X.H →ₗ[K] Y.H) = LinearMap.id := by
    ext x; simp
  refine domination_L X Y (sp.symm : X.H →ₗ[K] Y.H) (sp : Y.H →ₗ[K] X.H) halg ?_ hh hL hY
  rw [hid]
  exact isUnit_one

/-- **B by realization**: an algebraic operator completing `(h, L)` to an `sl₂`-triple. -/
theorem b_of_realization (X : LWorld K) (κ : Module.End K X.H) (hκ : κ ∈ X.Alg)
    (ht : IsSl2Triple X.h X.L κ) : X.B := by
  have : κ = X.Λ := lambda_unique ht X.triple
  show X.Λ ∈ X.Alg
  rw [← this]
  exact hκ

/-- **B along a deformation**: the transport of `Λ` is algebraic on the deformed member. -/
theorem b_of_deformation (X Y : LWorld K) (τ : X.H ≃ₗ[K] Y.H)
    (hh : (τ : X.H →ₗ[K] Y.H) ∘ₗ X.h = Y.h ∘ₗ (τ : X.H →ₗ[K] Y.H))
    (hL : (τ : X.H →ₗ[K] Y.H) ∘ₗ X.L = Y.L ∘ₗ (τ : X.H →ₗ[K] Y.H))
    (hdef : (τ : X.H →ₗ[K] Y.H) ∘ₗ X.Λ ∘ₗ (τ.symm : Y.H →ₗ[K] X.H) ∈ Y.Alg) : Y.B := by
  have hΛ := intertwine_of_L X.triple Y.triple (τ : X.H →ₗ[K] Y.H) hh hL
  have : (τ : X.H →ₗ[K] Y.H) ∘ₗ X.Λ ∘ₗ (τ.symm : Y.H →ₗ[K] X.H) = Y.Λ := by
    rw [← LinearMap.comp_assoc, hΛ, LinearMap.comp_assoc]
    ext y
    simp
  show Y.Λ ∈ Y.Alg
  rw [← this]
  exact hdef

/-- **Nonempty instance (G-NONVACUOUS)**: the identity specialization of `ℙ¹`. -/
theorem spec_b_nonvacuous : P1.B :=
  b_of_specialization P1 P1 (LinearEquiv.refl ℚ _) (fun u hu => by simp [hu]) (by ext; simp) (by ext; simp)
    P1_B

end SpecB

end GaiMua.Research.StandardConjectures
