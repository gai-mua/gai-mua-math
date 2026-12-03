import GaiMua.Research.StandardConjectures.ShimuraW8E

/-!
# W8 extended: unitary product fourfolds, the orthogonal series, and positive-definite blocks (M5, plan v12)

* `IsPDBlock`, `pdBlock_pos`, `w8e_pos` — a block whose form is `Σ_k F(φ y k)` for a positive-definite `F` on
  `ℝ^r`. This covers Hermitian blocks after realification. Example: the Helm–Tian–Xiao fourfolds
  `G(U(1, 2) × U(2, 1))`, whose `π`-part form is the realified Hermitian `M′(σ_π) ⊗ (counting form)`; `M′` is
  positive definite at tempered parameters with distinct Satake eigenvalues (engine `ugp.htx_checks`; Sylvester:
  `D₁ = 3`, `D₂ = 9 − |s₁|²`, `D₃ = ∏ |λ_i − λ_j|²`).
* `sym2_pos` — `(A/2)(x + y)² + (B/2)(x − y)² > 0` for `A, B > 0`, `(x, y) ≠ 0`.
* `prod_two_add_pos`, `prod_two_sub_pos` — `∏ (2 ± y_j) > 0` when every `y_j² < 4`.
* `so_series_pos` — the `PSO(2, 2m)` series: the matrix `[[a, b], [b, a]]` with `a ± b = c ∏ (2 ± y_j)` is positive
  definite at tempered parameters when `c > 0`.
-/

namespace GaiMua.Research.StandardConjectures.ShimuraW8H

open ShimuraW8

/-- A positive-definite block. -/
def IsPDBlock {V : Type*} [AddCommGroup V] [Module ℝ V] (q : LinearMap.BilinForm ℝ V) (S : Set V) : Prop :=
  ∃ (r m : ℕ) (F : (Fin r → ℝ) → ℝ) (φ : V → Fin m → Fin r → ℝ), (∀ x, x ≠ 0 → 0 < F x) ∧ F 0 = 0 ∧
    (∀ y ∈ S, φ y = 0 → y = 0) ∧ ∀ y ∈ S, q y y = ∑ k, F (φ y k)

/-- **Positive-definite blocks are positive.** -/
theorem pdBlock_pos {V : Type*} [AddCommGroup V] [Module ℝ V] (q : LinearMap.BilinForm ℝ V) (S : Set V)
    (hB : IsPDBlock q S) : ∀ y ∈ S, y ≠ 0 → 0 < q y y := by
  obtain ⟨r, m, F, φ, hF, hF0, hinj, hq⟩ := hB
  intro y hy h0
  rw [hq y hy]
  have hnn : ∀ k, 0 ≤ F (φ y k) := fun k => by
    by_cases h : φ y k = 0
    · rw [h, hF0]
    · exact (hF _ h).le
  obtain ⟨k, hk⟩ : ∃ k, φ y k ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h0 (hinj y hy (funext hn))
  exact lt_of_lt_of_le (hF _ hk) (Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ k))

/-- **W8e: unitary product fourfolds** (and any world whose cuspidal blocks are positive-definite). -/
theorem w8e_pos {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    (q : LinearMap.BilinForm ℝ V) (S : Set V) (p : ι → V → V) (amb : ι → Prop)
    (hdec : ∀ x ∈ S, x = ∑ i, p i x) (horth : ∀ x ∈ S, ∀ i j, i ≠ j → q (p i x) (p j x) = 0)
    (hamb : ∀ x ∈ S, ∀ i, amb i → p i x ≠ 0 → 0 < q (p i x) (p i x))
    (hcusp : ∀ i, ¬ amb i → IsPDBlock q (p i '' S)) : ∀ x ∈ S, x ≠ 0 → 0 < q x x :=
  block_pos_real q S p hdec horth fun x hx i h => by
    by_cases ha : amb i
    · exact hamb x hx i ha h
    · exact pdBlock_pos q _ (hcusp i ha) _ ⟨x, hx, rfl⟩ h

/-- `(A/2)(x + y)² + (B/2)(x − y)² > 0`. -/
theorem sym2_pos (A B x y : ℝ) (hA : 0 < A) (hB : 0 < B) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < A / 2 * (x + y) ^ 2 + B / 2 * (x - y) ^ 2 := by
  have : 0 < (x + y) ^ 2 ∨ 0 < (x - y) ^ 2 := by
    by_contra hn
    push Not at hn
    have e1 : x + y = 0 := by nlinarith [sq_nonneg (x + y), hn.1]
    have e2 : x - y = 0 := by nlinarith [sq_nonneg (x - y), hn.2]
    rcases h with h | h
    · exact h (by linarith)
    · exact h (by linarith)
  rcases this with h1 | h1
  · nlinarith [sq_nonneg (x - y)]
  · nlinarith [sq_nonneg (x + y)]

/-- `∏ (2 + y_j) > 0` when every `y_j² < 4`. -/
theorem prod_two_add_pos {m : ℕ} (y : Fin m → ℝ) (hy : ∀ j, y j ^ 2 < 4) : 0 < ∏ j, (2 + y j) :=
  Finset.prod_pos fun j _ => by nlinarith [hy j]

/-- `∏ (2 − y_j) > 0` when every `y_j² < 4`. -/
theorem prod_two_sub_pos {m : ℕ} (y : Fin m → ℝ) (hy : ∀ j, y j ^ 2 < 4) : 0 < ∏ j, (2 - y j) :=
  Finset.prod_pos fun j _ => by nlinarith [hy j]

/-- **The `PSO(2, 2m)` series at tempered parameters.** The form `a x² + 2bxy + a y²` with
`a = c(A + B)/2`, `b = c(A − B)/2`, `A = ∏ (2 + y_j)`, `B = ∏ (2 − y_j)` (Xiao–Zhu Lemma 9.4.2; engine
`unitarity.so_eigen`) is positive for `c > 0`. -/
theorem so_series_pos {m : ℕ} (c : ℝ) (hc : 0 < c) (y : Fin m → ℝ) (hy : ∀ j, y j ^ 2 < 4) (x z : ℝ)
    (h : x ≠ 0 ∨ z ≠ 0) :
    0 < c * ((∏ j, (2 + y j)) + (∏ j, (2 - y j))) / 2 * x ^ 2 +
      2 * (c * ((∏ j, (2 + y j)) - (∏ j, (2 - y j))) / 2) * x * z +
      c * ((∏ j, (2 + y j)) + (∏ j, (2 - y j))) / 2 * z ^ 2 := by
  have hA := prod_two_add_pos y hy
  have hB := prod_two_sub_pos y hy
  have key := sym2_pos (c * ∏ j, (2 + y j)) (c * ∏ j, (2 - y j)) x z (mul_pos hc hA) (mul_pos hc hB) h
  have e : c * ((∏ j, (2 + y j)) + (∏ j, (2 - y j))) / 2 * x ^ 2 +
      2 * (c * ((∏ j, (2 + y j)) - (∏ j, (2 - y j))) / 2) * x * z +
      c * ((∏ j, (2 + y j)) + (∏ j, (2 - y j))) / 2 * z ^ 2 =
      c * (∏ j, (2 + y j)) / 2 * (x + z) ^ 2 + c * (∏ j, (2 - y j)) / 2 * (x - z) ^ 2 := by ring
  rw [e]
  exact key

/-- **G-NONVACUOUS** for `IsPDBlock`: `V = ℝ`, `F x = (x 0)²`. -/
theorem pd_nonvacuous : ∀ x ∈ (Set.univ : Set ℝ), x ≠ 0 → 0 < LinearMap.mul ℝ ℝ x x := by
  refine w8e_pos (ι := Unit) (LinearMap.mul ℝ ℝ) Set.univ (fun _ x => x) (fun _ => False) (fun x _ => by simp)
    (fun x _ i j h => absurd (Subsingleton.elim i j) h) (fun _ _ _ h => h.elim) ?_
  intro i _
  refine ⟨1, 1, fun v => v 0 ^ 2, fun y _ _ => y, fun v hv => ?_, by simp, fun y _ h => ?_, fun y _ => ?_⟩
  · have : v 0 ≠ 0 := fun h => hv (funext fun j => by fin_cases j; exact h)
    positivity
  · simpa using congrFun (congrFun h 0) 0
  · simp [sq]

/-- **G-NONVACUOUS** for the orthogonal series: `m = 1`, `c = 1`, `y = 0`. -/
theorem so_series_nonvacuous :
    0 < (1 : ℝ) * ((∏ j : Fin 1, (2 + (0 : ℝ))) + (∏ j : Fin 1, (2 - (0 : ℝ)))) / 2 * 1 ^ 2 +
      2 * (1 * ((∏ j : Fin 1, (2 + (0 : ℝ))) - (∏ j : Fin 1, (2 - (0 : ℝ)))) / 2) * 1 * 0 +
      1 * ((∏ j : Fin 1, (2 + (0 : ℝ))) + (∏ j : Fin 1, (2 - (0 : ℝ)))) / 2 * 0 ^ 2 :=
  so_series_pos (m := 1) 1 one_pos (fun _ => 0) (fun _ => by norm_num) 1 0 (Or.inl one_ne_zero)

end GaiMua.Research.StandardConjectures.ShimuraW8H
