import GaiMua.Research.StandardConjectures.ShimuraW8

/-!
# W8 upgraded: from cycle products to congruence, and the orthogonal fourfolds (M5, plan v11)

**The congruence step.** Tian–Xiao (Duke Math. J. 168 (2019), Thm 4.3 and (4.4.6)) give the cycle products of the
intersection matrix `M` of the Goren–Oort cycles. Every cyclic product `M_{a₁a₂} ⋯ M_{a_ka₁}` equals that of
`G′ = d₀ G4(t) d₀`, with `d₀ = diag(p^{ℓ(a)/2})`. `cycle_congruence` uses only the lengths 1, 2, 3, the symmetry of
`M` and `G′`, and `G′_{ab} ≠ 0`, and concludes `M = s G′ s` for a sign vector `s`. This was the node at status C
in plan v10; it is now a theorem. `tlBlock_of_cycles` feeds it into `ShimuraW8.IsTLBlock`. The entries of `G4 t`
are `4, −2t, −2, t, t²`, nonzero for `t ≠ 0` (`g4_ne_zero`); `t = 0` means `α = −β`, which the
root-of-unity hypothesis excludes.

**The orthogonal fourfolds** (`PSO(2, 4)` at a prime where `V_p` is unramified and non-split; Xiao–Zhu, Examples
Lemma 9.4.2, Thm 9.4.4). The intersection matrix of the two families of basic-locus components on the `π`-part is
`c · [[4 + y₁y₂, 2(y₁ + y₂)], [2(y₁ + y₂), 4 + y₁y₂]]`, with `y_i = x_i + x_i⁻¹` and a constant `c` independent of
`π`.
* `so24_form` — the form is `c/2·((2 + y₁)(2 + y₂)(x + y)² + (2 − y₁)(2 − y₂)(x − y)²)`.
* `so24_calibration` — at the trivial representation, `y_i > 2`. The classes there are lifted, and the form on them is
  positive by Hodge–Riemann on the lift, so `c > 0`.
* `so24_pos` — at tempered parameters (`y_i² < 4`), the form is positive definite.
* `IsSOBlock`, `soBlock_pos`, `w8c_pos` — the blocks and the assembly.
* `gram_pos` — the realization step for every even `g`: a Gram matrix of independent vectors is positive definite.
-/

namespace GaiMua.Research.StandardConjectures.ShimuraW8E

open TLGram ShimuraW8

/-- **Cycle products of length `≤ 3` determine a symmetric matrix up to a diagonal sign congruence** (when the
comparison matrix has no zero entry). -/
theorem cycle_congruence {n : Type*} [Fintype n] (a0 : n) (M G : n → n → ℝ) (hMs : ∀ a b, M a b = M b a)
    (hGs : ∀ a b, G a b = G b a) (hG : ∀ a b, G a b ≠ 0) (h1 : ∀ a, M a a = G a a)
    (h2 : ∀ a b, M a b * M b a = G a b * G b a)
    (h3 : ∀ a b c, M a b * M b c * M c a = G a b * G b c * G c a) :
    ∃ s : n → ℝ, (∀ a, s a ≠ 0) ∧ ∀ a b, M a b = s a * G a b * s b := by
  set e : n → n → ℝ := fun a b => M a b / G a b with he
  have hM : ∀ a b, M a b = e a b * G a b := fun a b => by rw [he]; field_simp [hG a b]
  have hes : ∀ a b, e a b = e b a := fun a b => by rw [he]; simp only; rw [hMs, hGs]
  have he2 : ∀ a b, e a b * e a b = 1 := by
    intro a b
    have := h2 a b
    rw [hM a b, hM b a, hes b a, hGs b a] at this
    have hg : G a b * G a b ≠ 0 := mul_ne_zero (hG a b) (hG a b)
    have : (e a b * e a b - 1) * (G a b * G a b) = 0 := by linear_combination this
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hg)
  have he3 : ∀ a b c, e a b * e b c * e c a = 1 := by
    intro a b c
    have := h3 a b c
    rw [hM a b, hM b c, hM c a] at this
    have hg : G a b * G b c * G c a ≠ 0 := mul_ne_zero (mul_ne_zero (hG a b) (hG b c)) (hG c a)
    have : (e a b * e b c * e c a - 1) * (G a b * G b c * G c a) = 0 := by linear_combination this
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hg)
  refine ⟨fun a => e a a0, fun a h => by
    have := he2 a a0
    simp only at h
    rw [h, zero_mul] at this
    exact zero_ne_one this, fun a b => ?_⟩
  -- e a b = e a a0 * e a0 b, from the triangle (a, a0, b) and e² = 1
  have t := he3 a a0 b
  have hab : e a b = e a a0 * e a0 b := by
    have hba : e b a = e a b := hes b a
    rw [hba] at t
    calc e a b = e a b * (e a a0 * e a0 b * e a b) := by rw [t, mul_one]
      _ = (e a b * e a b) * (e a a0 * e a0 b) := by ring
      _ = e a a0 * e a0 b := by rw [he2, one_mul]
  rw [hM, hab, hes a0 b]
  ring

/-- The entries of `G4 t` are nonzero when `t ≠ 0`. -/
theorem g4_ne_zero (t : ℝ) (ht : t ≠ 0) : ∀ a b, G4 t a b ≠ 0 := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [G4, ht]

/-- **TL-blocks from cycle products.** -/
theorem tlBlock_of_cycles {V : Type*} [AddCommGroup V] [Module ℝ V] (q : LinearMap.BilinForm ℝ V) (S : Set V)
    (t : ℝ) (ht : t ^ 2 < 4) (ht0 : t ≠ 0) (d0 : Fin 6 → ℝ) (hd0 : ∀ i, 0 < d0 i) (M : Fin 6 → Fin 6 → ℝ)
    (hMs : ∀ a b, M a b = M b a)
    (h1 : ∀ a, M a a = d0 a * G4 t a a * d0 a)
    (h2 : ∀ a b, M a b * M b a = (d0 a * G4 t a b * d0 b) * (d0 b * G4 t b a * d0 a))
    (h3 : ∀ a b c, M a b * M b c * M c a =
      (d0 a * G4 t a b * d0 b) * (d0 b * G4 t b c * d0 c) * (d0 c * G4 t c a * d0 a))
    (m : ℕ) (φ : V → Fin 6 → Fin m → ℝ) (hinj : ∀ y ∈ S, φ y = 0 → y = 0)
    (hq : ∀ y ∈ S, q y y = ∑ k, ∑ i, ∑ j, φ y i k * M i j * φ y j k) : IsTLBlock q S := by
  have hGs : ∀ a b, d0 a * G4 t a b * d0 b = d0 b * G4 t b a * d0 a := by
    intro a b
    have : G4 t a b = G4 t b a := by fin_cases a <;> fin_cases b <;> simp [G4]
    rw [this]; ring
  have hG : ∀ a b, d0 a * G4 t a b * d0 b ≠ 0 := fun a b =>
    mul_ne_zero (mul_ne_zero (hd0 a).ne' (g4_ne_zero t ht0 a b)) (hd0 b).ne'
  obtain ⟨s, hs, hM⟩ := cycle_congruence 0 M (fun a b => d0 a * G4 t a b * d0 b) hMs hGs hG h1 h2 h3
  refine ⟨t, fun i => s i * d0 i, m, φ, ht, fun i => mul_ne_zero (hs i) (hd0 i).ne', hinj, fun y hy => ?_⟩
  rw [hq y hy]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hM]
  ring

/-- **The `PSO(2, 4)` form, diagonalized.** -/
theorem so24_form (c a b x y : ℝ) :
    c * ((4 + a * b) * x ^ 2 + 2 * (2 * (a + b)) * x * y + (4 + a * b) * y ^ 2) =
      c / 2 * ((2 + a) * (2 + b) * (x + y) ^ 2 + (2 - a) * (2 - b) * (x - y) ^ 2) := by ring

/-- **Calibration**: at the trivial representation (`a, b > 2`) the value on `(1, 0)` is a self-intersection of
lifted classes, positive by Hodge–Riemann on the lift; this forces `c > 0`. -/
theorem so24_calibration (c a b : ℝ) (ha : 2 < a) (hb : 2 < b) (hpos : 0 < c * (4 + a * b)) : 0 < c := by
  have : 0 < 4 + a * b := by nlinarith
  exact pos_of_mul_pos_left hpos this.le

/-- **Positivity at tempered parameters.** -/
theorem so24_pos (c a b : ℝ) (hc : 0 < c) (ha : a ^ 2 < 4) (hb : b ^ 2 < 4) (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < c * ((4 + a * b) * x ^ 2 + 2 * (2 * (a + b)) * x * y + (4 + a * b) * y ^ 2) := by
  rw [so24_form]
  have h2a : 0 < 2 + a := by nlinarith
  have h2b : 0 < 2 + b := by nlinarith
  have h2a' : 0 < 2 - a := by nlinarith
  have h2b' : 0 < 2 - b := by nlinarith
  have hA : 0 < (2 + a) * (2 + b) := mul_pos h2a h2b
  have hB : 0 < (2 - a) * (2 - b) := mul_pos h2a' h2b'
  have hxy : 0 < (x + y) ^ 2 ∨ 0 < (x - y) ^ 2 := by
    by_contra hn
    push Not at hn
    have e1 : x + y = 0 := by nlinarith [sq_nonneg (x + y), hn.1]
    have e2 : x - y = 0 := by nlinarith [sq_nonneg (x - y), hn.2]
    rcases h with h | h
    · exact h (by linarith)
    · exact h (by linarith)
  have hs : 0 < (2 + a) * (2 + b) * (x + y) ^ 2 + (2 - a) * (2 - b) * (x - y) ^ 2 := by
    rcases hxy with h | h
    · nlinarith [sq_nonneg (x - y)]
    · nlinarith [sq_nonneg (x + y)]
  positivity

/-- An `SO`-block: in injective coordinates `(φ₊, φ₋)`, the form is the `PSO(2, 4)` form tensored with the
counting form, at tempered parameters, with `c > 0`. -/
def IsSOBlock {V : Type*} [AddCommGroup V] [Module ℝ V] (q : LinearMap.BilinForm ℝ V) (S : Set V) : Prop :=
  ∃ (c a b : ℝ) (m : ℕ) (u w : V → Fin m → ℝ), 0 < c ∧ a ^ 2 < 4 ∧ b ^ 2 < 4 ∧
    (∀ y ∈ S, u y = 0 → w y = 0 → y = 0) ∧
    ∀ y ∈ S, q y y = ∑ k, c * ((4 + a * b) * u y k ^ 2 + 2 * (2 * (a + b)) * u y k * w y k +
      (4 + a * b) * w y k ^ 2)

/-- **`SO`-blocks are positive.** -/
theorem soBlock_pos {V : Type*} [AddCommGroup V] [Module ℝ V] (q : LinearMap.BilinForm ℝ V) (S : Set V)
    (hB : IsSOBlock q S) : ∀ y ∈ S, y ≠ 0 → 0 < q y y := by
  obtain ⟨c, a, b, m, u, w, hc, ha, hb, hinj, hq⟩ := hB
  intro y hy h0
  rw [hq y hy]
  have hnn : ∀ k, 0 ≤ c * ((4 + a * b) * u y k ^ 2 + 2 * (2 * (a + b)) * u y k * w y k +
      (4 + a * b) * w y k ^ 2) := by
    intro k
    by_cases h : u y k ≠ 0 ∨ w y k ≠ 0
    · exact (so24_pos c a b hc ha hb _ _ h).le
    · push Not at h
      rw [h.1, h.2]
      simp
  obtain ⟨k, hk⟩ : ∃ k, u y k ≠ 0 ∨ w y k ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h0 (hinj y hy (funext fun k => (hn k).1) (funext fun k => (hn k).2))
  exact lt_of_lt_of_le (so24_pos c a b hc ha hb _ _ hk) (Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ k))

/-- **W8c: the orthogonal Shimura fourfold.** -/
theorem w8c_pos {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    (q : LinearMap.BilinForm ℝ V) (S : Set V) (p : ι → V → V) (amb : ι → Prop)
    (hdec : ∀ x ∈ S, x = ∑ i, p i x) (horth : ∀ x ∈ S, ∀ i j, i ≠ j → q (p i x) (p j x) = 0)
    (hamb : ∀ x ∈ S, ∀ i, amb i → p i x ≠ 0 → 0 < q (p i x) (p i x))
    (hcusp : ∀ i, ¬ amb i → IsSOBlock q (p i '' S)) : ∀ x ∈ S, x ≠ 0 → 0 < q x x :=
  block_pos_real q S p hdec horth fun x hx i h => by
    by_cases ha : amb i
    · exact hamb x hx i ha h
    · exact soBlock_pos q _ (hcusp i ha) _ ⟨x, hx, rfl⟩ h

/-- **W8a at status E**: the assembly with TL-blocks built from the cycle products. -/
theorem w8a_cycles_pos {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    (q : LinearMap.BilinForm ℝ V) (S : Set V) (p : ι → V → V) (amb : ι → Prop)
    (hdec : ∀ x ∈ S, x = ∑ i, p i x) (horth : ∀ x ∈ S, ∀ i j, i ≠ j → q (p i x) (p j x) = 0)
    (hamb : ∀ x ∈ S, ∀ i, amb i → p i x ≠ 0 → 0 < q (p i x) (p i x))
    (hcyc : ∀ i, ¬ amb i → ∃ (t : ℝ) (d0 : Fin 6 → ℝ) (M : Fin 6 → Fin 6 → ℝ) (m : ℕ)
      (φ : V → Fin 6 → Fin m → ℝ), t ^ 2 < 4 ∧ t ≠ 0 ∧ (∀ i, 0 < d0 i) ∧ (∀ a b, M a b = M b a) ∧
      (∀ a, M a a = d0 a * G4 t a a * d0 a) ∧
      (∀ a b, M a b * M b a = (d0 a * G4 t a b * d0 b) * (d0 b * G4 t b a * d0 a)) ∧
      (∀ a b c, M a b * M b c * M c a =
        (d0 a * G4 t a b * d0 b) * (d0 b * G4 t b c * d0 c) * (d0 c * G4 t c a * d0 a)) ∧
      (∀ y ∈ p i '' S, φ y = 0 → y = 0) ∧
      ∀ y ∈ p i '' S, q y y = ∑ k, ∑ i, ∑ j, φ y i k * M i j * φ y j k) : ∀ x ∈ S, x ≠ 0 → 0 < q x x :=
  w8a_pos q S p amb hdec horth hamb fun i hi => by
    obtain ⟨t, d0, M, m, φ, ht, ht0, hd0, hMs, h1, h2, h3, hinj, hq⟩ := hcyc i hi
    exact tlBlock_of_cycles q _ t ht ht0 d0 hd0 M hMs h1 h2 h3 m φ hinj hq

/-- **Gram matrices of independent vectors are positive definite** (the realization step of Satake unitarity:
`(−1)^{g/2} G(−2, 2 cos θ)` is the Gram matrix of the singlet vectors with the Satake twist in `(ℂ²)^{⊗g}`, a real
inner product space after realification; engine `unitarity.realization_check`). -/
theorem gram_pos {n E : Type*} [Fintype n] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : n → E)
    (G : n → n → ℝ) (hG : ∀ i j, G i j = inner ℝ (v i) (v j))
    (hind : ∀ x : n → ℝ, ∑ i, x i • v i = 0 → x = 0) :
    ∀ x : n → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * G i j * x j := by
  intro x hx
  have e : ∑ i, ∑ j, x i * G i j * x j = inner ℝ (∑ i, x i • v i) (∑ j, x j • v j) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, hG]
    ring
  rw [e]
  exact real_inner_self_pos.mpr fun h => hx (hind x h)

/-- **G-NONVACUOUS**: `so24_pos` at `c = 1`, `a = b = 0`. -/
theorem so24_nonvacuous : 0 < (1 : ℝ) * ((4 + 0 * 0) * 1 ^ 2 + 2 * (2 * (0 + 0)) * 1 * 0 + (4 + 0 * 0) * 0 ^ 2) :=
  so24_pos 1 0 0 one_pos (by norm_num) (by norm_num) 1 0 (Or.inl one_ne_zero)

/-- **G-NONVACUOUS**: `cycle_congruence` with `M = G = 1` on one point. -/
theorem cycle_nonvacuous : ∃ s : Unit → ℝ, (∀ a, s a ≠ 0) ∧ ∀ a b, (fun _ _ => (1 : ℝ)) a b = s a * 1 * s b :=
  cycle_congruence () (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => one_ne_zero)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)

end GaiMua.Research.StandardConjectures.ShimuraW8E
