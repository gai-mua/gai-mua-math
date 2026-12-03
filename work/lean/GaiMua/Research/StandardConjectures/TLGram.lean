import GaiMua.Research.StandardConjectures.SpinorTate

/-!
# The periodic Temperley–Lieb Gram matrix at `g = 4`: Ramanujan forces the Hodge sign (M5, plan v10 D1, E30)

On a quaternionic Shimura fourfold over `F̄_p` (`p` inert in the quartic totally real field), there are six
Goren–Oort cycles of codimension `2`, labelled by the periodic semi-meanders with four nodes and two arcs. On the
`π`-isotypic part, the cycle products of their intersection matrix are those of the Gram matrix `G4 t` of the
link representation of the periodic Temperley–Lieb algebra (Tian–Xiao, Duke Math. J. 168 (2019), Thm 3.5, 4.3):
* a contractible loop has weight `−2`;
* a non-contractible loop has weight `t`, with `t² = (α + β)²/(αβ)`.

* `G4`, `Q4` — the matrix, in the state order of the engine (`discover/tlgram.py`), and its quadratic form.
* `q4_ldl` — the LDL identity: `Q4 t x` is
  `4y₁² + (4 − t²)y₂² + 3y₃² + ¾(4 − t²)y₄² + ⅔(4 − t²)y₅² + (4 − t²)²/6·y₆²`, with `y = Lᵀx` polynomial in `t`.
* `tl4_pos` — **for `t² < 4`, `G4 t` is positive definite.** By Ramanujan, `t = 2 cos θ`, and `t² < 4` is the
  genericity `α ≠ β`.
* `tl4_degenerate` (`t = 2`) and `tl4_indefinite` (`t = 5/2`) — the condition is sharp: without purity, the
  Hodge sign fails.
* `congr_signs` — a congruence `C = D G D` (with `D` diagonal, invertible) preserves positivity. This is the step
  from "the same cycle products and the same moduli of the entries" to "the same signature".
* `tensor_pos` — `C ⊗ ⟨ , ⟩` is positive when `C` is positive. Here `⟨ , ⟩` is the counting form on the functions
  of the Shimura set of the definite inner form, so the multiplicity spaces cost nothing.
-/

namespace GaiMua.Research.StandardConjectures.TLGram

/-- The Gram matrix of the periodic link states (4 nodes, 2 arcs) at the loop weights `−2`, `t`. -/
def G4 (t : ℝ) : Fin 6 → Fin 6 → ℝ :=
  ![![4, -2 * t, -2, t, -2 * t, -2],
    ![-2 * t, 4, t, -2, t ^ 2, t],
    ![-2, t, 4, -2 * t, t, t ^ 2],
    ![t, -2, -2 * t, 4, -2, -2 * t],
    ![-2 * t, t ^ 2, t, -2, 4, t],
    ![-2, t, t ^ 2, -2 * t, t, 4]]

/-- Its quadratic form. -/
def Q4 (t : ℝ) (x : Fin 6 → ℝ) : ℝ := ∑ i, ∑ j, x i * G4 t i j * x j

/-- **The LDL identity.** -/
theorem q4_ldl (t : ℝ) (x : Fin 6 → ℝ) :
    Q4 t x =
      4 * (x 0 - t / 2 * x 1 - 1 / 2 * x 2 + t / 4 * x 3 - t / 2 * x 4 - 1 / 2 * x 5) ^ 2 +
      (4 - t ^ 2) * (x 1 - 1 / 2 * x 3) ^ 2 +
      3 * (x 2 - t / 2 * x 3 + (t ^ 2 - 1) / 3 * x 5) ^ 2 +
      3 / 4 * (4 - t ^ 2) * (x 3 - 2 / 3 * x 4 - 2 * t / 3 * x 5) ^ 2 +
      2 / 3 * (4 - t ^ 2) * (x 4 - t / 2 * x 5) ^ 2 +
      (4 - t ^ 2) ^ 2 / 6 * x 5 ^ 2 := by
  simp [Q4, G4, Fin.sum_univ_six]
  ring

/-- **Positivity for `t² < 4`.** -/
theorem tl4_pos (t : ℝ) (ht : t ^ 2 < 4) (x : Fin 6 → ℝ) (hx : x ≠ 0) : 0 < Q4 t x := by
  rw [q4_ldl]
  have ha : 0 < 4 - t ^ 2 := by linarith
  set y1 := x 0 - t / 2 * x 1 - 1 / 2 * x 2 + t / 4 * x 3 - t / 2 * x 4 - 1 / 2 * x 5
  set y2 := x 1 - 1 / 2 * x 3
  set y3 := x 2 - t / 2 * x 3 + (t ^ 2 - 1) / 3 * x 5
  set y4 := x 3 - 2 / 3 * x 4 - 2 * t / 3 * x 5
  set y5 := x 4 - t / 2 * x 5
  have n1 : 0 ≤ 4 * y1 ^ 2 := by positivity
  have n2 : 0 ≤ (4 - t ^ 2) * y2 ^ 2 := by positivity
  have n3 : 0 ≤ 3 * y3 ^ 2 := by positivity
  have n4 : 0 ≤ 3 / 4 * (4 - t ^ 2) * y4 ^ 2 := by positivity
  have n5 : 0 ≤ 2 / 3 * (4 - t ^ 2) * y5 ^ 2 := by positivity
  have n6 : 0 ≤ (4 - t ^ 2) ^ 2 / 6 * x 5 ^ 2 := by positivity
  by_contra hle
  have hle' : 4 * y1 ^ 2 + (4 - t ^ 2) * y2 ^ 2 + 3 * y3 ^ 2 + 3 / 4 * (4 - t ^ 2) * y4 ^ 2 +
      2 / 3 * (4 - t ^ 2) * y5 ^ 2 + (4 - t ^ 2) ^ 2 / 6 * x 5 ^ 2 ≤ 0 := not_lt.mp hle
  have ha2 : 0 < (4 - t ^ 2) ^ 2 / 6 := by positivity
  have e6 : x 5 = 0 := by
    have : (4 - t ^ 2) ^ 2 / 6 * x 5 ^ 2 = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left ha2.ne'
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have e5 : y5 = 0 := by
    have : 2 / 3 * (4 - t ^ 2) * y5 ^ 2 = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left (by positivity)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have e4 : y4 = 0 := by
    have : 3 / 4 * (4 - t ^ 2) * y4 ^ 2 = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left (by positivity)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have e3 : y3 = 0 := by
    have : 3 * y3 ^ 2 = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left (by norm_num)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have e2 : y2 = 0 := by
    have : (4 - t ^ 2) * y2 ^ 2 = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left ha.ne'
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have e1 : y1 = 0 := by
    have : 4 * y1 ^ 2 = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left (by norm_num)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have x4 : x 4 = 0 := by simp only [y5] at e5; rw [e6] at e5; linarith
  have x3 : x 3 = 0 := by simp only [y4] at e4; rw [e6, x4] at e4; linarith
  have x2 : x 2 = 0 := by simp only [y3] at e3; rw [e6, x3] at e3; linarith
  have x1 : x 1 = 0 := by simp only [y2] at e2; rw [x3] at e2; linarith
  have x0 : x 0 = 0 := by simp only [y1] at e1; rw [e6, x4, x3, x2, x1] at e1; linarith
  apply hx
  funext i
  fin_cases i
  · exact x0
  · exact x1
  · exact x2
  · exact x3
  · exact x4
  · exact e6

/-- **Sharpness at `t = 2`**: a nonzero null vector (`α = β`, the degenerate Satake parameter). -/
theorem tl4_degenerate : Q4 2 ![1, 1, 0, 0, 0, 0] = 0 := by
  rw [q4_ldl]
  simp
  norm_num

/-- **Sharpness beyond Ramanujan**: at `t = 5/2` the form takes a negative value. -/
theorem tl4_indefinite : Q4 (5 / 2) ![1, 1, 0, 0, 0, 0] < 0 := by
  rw [q4_ldl]
  simp
  norm_num

/-- **Congruence by an invertible diagonal matrix preserves positivity.** -/
theorem congr_signs {n : Type*} [Fintype n] (G C : n → n → ℝ) (d : n → ℝ) (hd : ∀ i, d i ≠ 0)
    (hC : ∀ i j, C i j = d i * G i j * d j)
    (hG : ∀ x : n → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * G i j * x j) :
    ∀ x : n → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * C i j * x j := by
  intro x hx
  have hdx : (fun i => d i * x i) ≠ 0 := by
    intro h
    apply hx
    funext i
    have := congrFun h i
    simp only [Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left (hd i)
  have := hG _ hdx
  calc (0 : ℝ) < ∑ i, ∑ j, (d i * x i) * G i j * (d j * x j) := this
    _ = ∑ i, ∑ j, x i * C i j * x j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hC]
        ring

/-- **The tensor lemma**: `C ⊗ (counting form)` on `n × m` is positive when `C` is positive on `n`. -/
theorem tensor_pos {n m : Type*} [Fintype n] [Fintype m] (C : n → n → ℝ)
    (hC : ∀ x : n → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * C i j * x j) (X : n → m → ℝ) (hX : X ≠ 0) :
    0 < ∑ k, ∑ i, ∑ j, X i k * C i j * X j k := by
  have hnn : ∀ k, 0 ≤ ∑ i, ∑ j, X i k * C i j * X j k := by
    intro k
    by_cases h : (fun i => X i k) = 0
    · have : ∀ i, X i k = 0 := fun i => congrFun h i
      simp [this]
    · exact (hC _ h).le
  obtain ⟨k, hk⟩ : ∃ k, (fun i => X i k) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hX
    funext i k
    exact congrFun (hall k) i
  exact lt_of_lt_of_le (hC _ hk) (Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ k))

/-- **G-NONVACUOUS**: `tl4_pos` at `t = 1` on the first basis vector. -/
theorem tl4_nonvacuous : 0 < Q4 1 ![1, 0, 0, 0, 0, 0] :=
  tl4_pos 1 (by norm_num) _ (by intro h; have := congrFun h 0; simp at this)

end GaiMua.Research.StandardConjectures.TLGram
