import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import GaiMua.Core.Base.ModFour

/-!
# Hodge type in codimension 2 on a product of two surfaces: the split part, and the window (M5-5, A2)

Let `S`, `S'` be smooth projective surfaces over a field, with ample classes `h`, `h'`, `δ = h² > 0`, `δ' = h'² > 0`.
Write `NS(S) = ℝh ⊕ V₀` with the intersection form negative definite on `V₀ = h^⊥` (the Hodge index theorem, valid
in every characteristic), and likewise `NS(S') = ℝh' ⊕ W₀`. On `X = S × S'`, `L = h ⊗ 1 + 1 ⊗ h'`, the **split**
classes of codimension 2 are

  `a = x (pt ⊗ 1) + y (1 ⊗ pt') + c (h ⊗ h') + Σ r_j (h ⊗ e'_j) + Σ s_i (e_i ⊗ h') + Σ T_ij (e_i ⊗ e'_j)`

(`e_i` a basis of `V₀` with Gram matrix `B`, `e'_j` of `W₀` with Gram matrix `B'`). By the Künneth formula,
`L · a = pt ⊗ ((x + cδ) h' + δ Σ r_j e'_j) + ((y + cδ') h + δ' Σ s_i e_i) ⊗ pt'`, and
`deg(a²) = 2xy + δδ'c² + δ rᵀB'r + δ' sᵀBs + tr(B T B' Tᵀ)`. These two formulas are `splitL` and `splitQ`.

* `split_prim` — `a` is primitive (`L · a = 0`) exactly when `x = −cδ`, `y = −cδ'`, `r = 0`, `s = 0`;
* `split_q_prim` — on a primitive class, `q(a) = deg(a²) = 3δδ'c² + tr(B T B' Tᵀ)`;
* `kq_pos` — for negative definite `B`, `B'` and `T ≠ 0`, `Σ T_ij T_kl B_ik B'_jl > 0` (the Kronecker product of the
  positive definite `−B`, `−B'` is positive definite);
* `split_hodge` — **the Hodge-type form is positive definite on the primitive split classes**;
* `product_window` — with the transcendental block: if the primitive classes are the orthogonal sum of the split
  part and a block `U` of rank at most 3, and `s₋ ≡ 0 (mod 4)` on the whole (Ancona–Marmora, Comment. Math. Helv.
  2025, Cor. 3.7, for products of K3 surfaces with a CM lifting: a literature input), then `U` is positive.
-/

namespace GaiMua.Research.StandardConjectures.Products

open Matrix GaiMua.Attack GaiMua.Discover

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A split class of codimension 2 on `S × S'`, in the coordinates above. -/
structure Split (ι κ : Type*) where
  x : ℝ
  y : ℝ
  c : ℝ
  r : κ → ℝ
  s : ι → ℝ
  T : Matrix ι κ ℝ

/-- The two components of `L · a`: the coefficients in `pt ⊗ NS(S')` (along `h'` and along `W₀`) and in
`NS(S) ⊗ pt'` (along `h` and along `V₀`). -/
def splitL (δ δ' : ℝ) (a : Split ι κ) : (ℝ × (κ → ℝ)) × (ℝ × (ι → ℝ)) :=
  ((a.x + a.c * δ, δ • a.r), (a.y + a.c * δ', δ' • a.s))

/-- The `V₀ ⊗ W₀` part of `deg(a²)`: `Σ T_ij T_kl B_ik B'_jl` (`= tr(B T B' Tᵀ)`). -/
def kq (B : Matrix ι ι ℝ) (B' : Matrix κ κ ℝ) (T : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, T i j * (B i k * B' j l) * T k l

/-- `deg(a²)`. -/
noncomputable def splitQ (δ δ' : ℝ) (B : Matrix ι ι ℝ) (B' : Matrix κ κ ℝ) (a : Split ι κ) : ℝ :=
  2 * a.x * a.y + δ * δ' * a.c ^ 2 + δ * (a.r ⬝ᵥ (B' *ᵥ a.r)) + δ' * (a.s ⬝ᵥ (B *ᵥ a.s)) +
    kq B B' a.T

/-- **The primitive split classes.** -/
theorem split_prim {δ δ' : ℝ} (hδ : δ ≠ 0) (hδ' : δ' ≠ 0) (a : Split ι κ) :
    splitL δ δ' a = ((0, 0), (0, 0)) ↔ a.x = -(a.c * δ) ∧ a.y = -(a.c * δ') ∧ a.r = 0 ∧ a.s = 0 := by
  simp only [splitL, Prod.mk.injEq, smul_eq_zero, hδ, hδ', false_or]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨by linarith, by linarith, h2, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by rw [h1]; ring, h3⟩, by rw [h2]; ring, h4⟩

/-- **The form on a primitive split class.** -/
theorem split_q_prim {δ δ' : ℝ} (hδ : δ ≠ 0) (hδ' : δ' ≠ 0) (B : Matrix ι ι ℝ) (B' : Matrix κ κ ℝ) (a : Split ι κ)
    (ha : splitL δ δ' a = ((0, 0), (0, 0))) :
    splitQ δ δ' B B' a = 3 * δ * δ' * a.c ^ 2 + kq B B' a.T := by
  obtain ⟨h1, h2, h3, h4⟩ := (split_prim hδ hδ' a).mp ha
  simp only [splitQ, h1, h2, h3, h4, mulVec_zero, dotProduct_zero, mul_zero, add_zero]
  ring

/-- **The Kronecker form of two negative definite matrices is positive on `T ≠ 0`.** -/
theorem kq_pos {B : Matrix ι ι ℝ} {B' : Matrix κ κ ℝ} (hB : (-B).PosDef) (hB' : (-B').PosDef)
    {T : Matrix ι κ ℝ} (hT : T ≠ 0) : 0 < kq B B' T := by
  have hK : (kroneckerMap (· * ·) (-B) (-B')).PosDef := hB.kronecker hB'
  let v : ι × κ → ℝ := fun p => T p.1 p.2
  have hv : v ≠ 0 := by
    intro h0
    apply hT
    ext i j
    exact congrFun h0 (i, j)
  have hpos := hK.dotProduct_mulVec_pos hv
  simp only [star_trivial, dotProduct, mulVec, kroneckerMap_apply, Fintype.sum_prod_type] at hpos
  convert hpos using 1
  simp only [kq, Finset.mul_sum, v]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.neg_apply]
  ring

/-- **Hodge type on the split part of `S × S'`.** With `δ, δ' > 0` and the intersection forms negative definite on
`h^⊥`, `h'^⊥` (the Hodge index theorem on `S` and on `S'`), the form `q = deg(a²)` is positive on every nonzero
primitive split class of codimension 2. -/
theorem split_hodge {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') {B : Matrix ι ι ℝ} {B' : Matrix κ κ ℝ}
    (hB : (-B).PosDef) (hB' : (-B').PosDef) (a : Split ι κ) (ha : splitL δ δ' a = ((0, 0), (0, 0)))
    (h0 : a ≠ ⟨0, 0, 0, 0, 0, 0⟩) : 0 < splitQ δ δ' B B' a := by
  rw [split_q_prim hδ.ne' hδ'.ne' B B' a ha]
  obtain ⟨h1, h2, h3, h4⟩ := (split_prim hδ.ne' hδ'.ne' a).mp ha
  by_cases hT : a.T = 0
  · have hc : a.c ≠ 0 := by
      intro hc
      apply h0
      cases a
      simp_all
    rw [hT]
    simp only [kq, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    have : 0 < a.c ^ 2 := by positivity
    positivity
  · have := kq_pos hB hB' hT
    have : 0 ≤ 3 * δ * δ' * a.c ^ 2 := by positivity
    linarith

/-- **Nonempty instance (G-NONVACUOUS):** `ℙ¹ × ℙ¹`-like data with one-dimensional `V₀`, `W₀` (`B = B' = (−2)`),
the class `e ⊗ e'` (`T = 1`) is primitive with `q = 4`. -/
theorem split_nonvacuous :
    splitL (2 : ℝ) 2 (⟨0, 0, 0, 0, 0, 1⟩ : Split Unit Unit) = ((0, 0), (0, 0)) ∧
      splitQ 2 2 (-2 : Matrix Unit Unit ℝ) (-2) (⟨0, 0, 0, 0, 0, 1⟩ : Split Unit Unit) = 4 := by
  refine ⟨by simp [splitL], ?_⟩
  simp [splitQ, kq]
  rw [show (2 : Matrix Unit Unit ℝ) () () = 2 from rfl]
  norm_num

/-! ## The window on the product -/

/-- **The window on `S × S'`.** Let the primitive classes of codimension 2 be diagonalized as the split part `w`
(positive by `split_hodge`) followed by the transcendental block `u`. If `s₋ ≡ 0 (mod 4)` on the whole — for products of
K3 surfaces with a CM lifting this is Ancona–Marmora, Cor. 3.7, a literature input — and `u` has rank at most 3, the
whole form is positive: the Hodge-type conjecture in codimension 2 holds on `S × S'`. -/
theorem product_window (w u : List ℤ) (hw : ∀ a ∈ w, 0 < a) (hu : u.length ≤ 3)
    (hAM : GaiMua.Discover.negs (w ++ u) % 4 = 0) : GaiMua.Discover.negs (w ++ u) = 0 := by
  have h := GaiMua.Base.ModFour.window_definite w u hw hu hAM
  have hw0 : negs w = 0 := by
    simp only [negs, signs, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq, not_lt]
    exact fun a ha => (hw a ha).le
  have hadd : negs (w ++ u) = negs w + negs u := by
    simp [negs, signs, List.filter_append]
  omega

end GaiMua.Research.StandardConjectures.Products
