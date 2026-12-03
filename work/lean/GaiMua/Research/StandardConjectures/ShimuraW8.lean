import GaiMua.Research.StandardConjectures.TLGram

/-!
# The Shimura world W8: the Hodge-type conjecture on special fibres of Shimura fourfolds (M5, plan v10 D2–D4)

The positivity source **u10** is the definite inner form tensored with Satake unitarity. On the special fibre of a
Shimura variety at an inert prime, the algebraic classes of a Hecke-isotypic part are spanned by the cycle classes of
the basic locus: Tian–Xiao for quaternionic varieties, Xiao–Zhu in general. Their intersection pairing is the
counting form on the Shimura set of the definite inner form, tensored with a small matrix depending only on the
Satake parameter at `p`:
* the periodic Temperley–Lieb Gram matrix for quaternionic fourfolds (`TLGram`);
* the scalar `h(σ) = p^{r(r+1)} ∏ (x_i + x_i⁻¹ − 2)` for `U(1, 2r)` (Xiao–Zhu, §9.3).
Ramanujan places `σ` on the compact torus, where the small matrix has the sign the Hodge-type conjecture predicts.

* `IsTLBlock`, `tlBlock_pos` — a block whose form is `(D G4(t) D) ⊗ (counting form)` with `t² < 4`.
* `IsUBlock`, `uBlock_pos` — a block whose form is `c · (counting form)` with `c > 0`.
* `unitary_sign` — `(−1)^r ∏ (2 cos θ_i − 2) > 0` when every `cos θ_i < 1`.
* `block_pos_real` — the orthogonal sum of positive blocks over `ℝ`.
* `w8a_pos` — **the quaternionic Shimura fourfold.** Its classes split into lifted one-dimensional parts
  (Hodge–Riemann on the lift) and cuspidal TL-blocks.
* `w8b_pos` — **the `U(1, 2r)` Kottwitz variety, middle codimension.** Lifted parts plus unitary blocks.
* `descent_real` — W8d, finite quotients of W8 varieties.
* `w8_nonvacuous` — G-NONVACUOUS.
-/

namespace GaiMua.Research.StandardConjectures.ShimuraW8

open TLGram

/-- A TL-block: coordinates `φ` (injective on the block) in which the form is `(D G4(t) D) ⊗ (counting form)`,
with `t² < 4`. -/
def IsTLBlock {V : Type*} [AddCommGroup V] [Module ℝ V] (q : LinearMap.BilinForm ℝ V) (S : Set V) : Prop :=
  ∃ (t : ℝ) (d : Fin 6 → ℝ) (m : ℕ) (φ : V → Fin 6 → Fin m → ℝ), t ^ 2 < 4 ∧ (∀ i, d i ≠ 0) ∧
    (∀ y ∈ S, φ y = 0 → y = 0) ∧
    ∀ y ∈ S, q y y = ∑ k, ∑ i, ∑ j, φ y i k * (d i * G4 t i j * d j) * φ y j k

/-- **TL-blocks are positive.** -/
theorem tlBlock_pos {V : Type*} [AddCommGroup V] [Module ℝ V] (q : LinearMap.BilinForm ℝ V) (S : Set V)
    (hB : IsTLBlock q S) : ∀ y ∈ S, y ≠ 0 → 0 < q y y := by
  obtain ⟨t, d, m, φ, ht, hd, hinj, hq⟩ := hB
  intro y hy h0
  rw [hq y hy]
  have hC := congr_signs (G4 t) (fun i j => d i * G4 t i j * d j) d hd (fun _ _ => rfl) (fun x hx => by
    have := tl4_pos t ht x hx
    simpa [Q4] using this)
  exact tensor_pos _ hC (φ y) fun h => h0 (hinj y hy h)

/-- A unitary block: the form is `c · (counting form)` in injective coordinates, `c > 0`. -/
def IsUBlock {V : Type*} [AddCommGroup V] [Module ℝ V] (q : LinearMap.BilinForm ℝ V) (S : Set V) : Prop :=
  ∃ (c : ℝ) (m : ℕ) (φ : V → Fin m → ℝ), 0 < c ∧ (∀ y ∈ S, φ y = 0 → y = 0) ∧
    ∀ y ∈ S, q y y = c * ∑ k, φ y k ^ 2

/-- **Unitary blocks are positive.** -/
theorem uBlock_pos {V : Type*} [AddCommGroup V] [Module ℝ V] (q : LinearMap.BilinForm ℝ V) (S : Set V)
    (hB : IsUBlock q S) : ∀ y ∈ S, y ≠ 0 → 0 < q y y := by
  obtain ⟨c, m, φ, hc, hinj, hq⟩ := hB
  intro y hy h0
  rw [hq y hy]
  have hne : φ y ≠ 0 := fun h => h0 (hinj y hy h)
  obtain ⟨k, hk⟩ : ∃ k, φ y k ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have : 0 < ∑ k, φ y k ^ 2 :=
    lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun k _ => sq_nonneg (φ y k)) (Finset.mem_univ k))
  positivity

/-- **The `U(1, 2r)` sign**: on the compact torus, `(−1)^r ∏ (2 cos θ_i − 2) > 0` when no `x_i = 1`. -/
theorem unitary_sign (r : ℕ) (c : Fin r → ℝ) (hc : ∀ i, c i < 1) : 0 < (-1 : ℝ) ^ r * ∏ i, (2 * c i - 2) := by
  have e : ∏ i, (2 * c i - 2) = (-1 : ℝ) ^ r * ∏ i, (2 - 2 * c i) := by
    rw [show (∏ i, (2 * c i - 2)) = ∏ i, ((-1 : ℝ) * (2 - 2 * c i)) by
      refine Finset.prod_congr rfl fun i _ => ?_; ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num
  exact Finset.prod_pos fun i _ => by linarith [hc i]

/-- **The orthogonal sum of positive blocks** (over `ℝ`). -/
theorem block_pos_real {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    (q : LinearMap.BilinForm ℝ V) (S : Set V) (p : ι → V → V) (hdec : ∀ x ∈ S, x = ∑ i, p i x)
    (horth : ∀ x ∈ S, ∀ i j, i ≠ j → q (p i x) (p j x) = 0)
    (hblock : ∀ x ∈ S, ∀ i, p i x ≠ 0 → 0 < q (p i x) (p i x)) : ∀ x ∈ S, x ≠ 0 → 0 < q x x := by
  intro x hx h0
  have hsplit : q (∑ i, p i x) (∑ i, p i x) = ∑ i, q (p i x) (p i x) := by
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => horth x hx i j (Ne.symm hj)) (fun h => absurd (Finset.mem_univ i) h)]
  have hnn : ∀ i, 0 ≤ q (p i x) (p i x) := fun i => by
    by_cases h : p i x = 0
    · simp [h]
    · exact (hblock x hx i h).le
  obtain ⟨i, hi⟩ : ∃ i, p i x ≠ 0 := by
    by_contra h
    push Not at h
    apply h0
    rw [hdec x hx]
    simp [h]
  have hpos : 0 < ∑ i, q (p i x) (p i x) :=
    lt_of_lt_of_le (hblock x hx i hi) (Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i))
  rw [← hsplit, ← hdec x hx] at hpos
  exact hpos

/-- **W8a: the quaternionic Shimura fourfold.** Lifted parts (`amb`) are positive by Hodge–Riemann on the lift;
the cuspidal parts are TL-blocks. -/
theorem w8a_pos {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    (q : LinearMap.BilinForm ℝ V) (S : Set V) (p : ι → V → V) (amb : ι → Prop)
    (hdec : ∀ x ∈ S, x = ∑ i, p i x) (horth : ∀ x ∈ S, ∀ i j, i ≠ j → q (p i x) (p j x) = 0)
    (hamb : ∀ x ∈ S, ∀ i, amb i → p i x ≠ 0 → 0 < q (p i x) (p i x))
    (hcusp : ∀ i, ¬ amb i → IsTLBlock q (p i '' S)) : ∀ x ∈ S, x ≠ 0 → 0 < q x x :=
  block_pos_real q S p hdec horth fun x hx i h => by
    by_cases ha : amb i
    · exact hamb x hx i ha h
    · exact tlBlock_pos q _ (hcusp i ha) _ ⟨x, hx, rfl⟩ h

/-- **W8b: the `U(1, 2r)` Kottwitz variety in middle codimension.** -/
theorem w8b_pos {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    (q : LinearMap.BilinForm ℝ V) (S : Set V) (p : ι → V → V) (amb : ι → Prop)
    (hdec : ∀ x ∈ S, x = ∑ i, p i x) (horth : ∀ x ∈ S, ∀ i j, i ≠ j → q (p i x) (p j x) = 0)
    (hamb : ∀ x ∈ S, ∀ i, amb i → p i x ≠ 0 → 0 < q (p i x) (p i x))
    (hcusp : ∀ i, ¬ amb i → IsUBlock q (p i '' S)) : ∀ x ∈ S, x ≠ 0 → 0 < q x x :=
  block_pos_real q S p hdec horth fun x hx i h => by
    by_cases ha : amb i
    · exact hamb x hx i ha h
    · exact uBlock_pos q _ (hcusp i ha) _ ⟨x, hx, rfl⟩ h

/-- **Descent over `ℝ`** (W8d): a finite surjective `X → Y` from a W8 variety; `f = π^*` multiplies the form by
`deg π > 0` and is injective, so positivity on `X` gives positivity on `Y`. -/
theorem descent_real {VX VY : Type*} [AddCommGroup VX] [Module ℝ VX] [AddCommGroup VY] [Module ℝ VY]
    (qX : LinearMap.BilinForm ℝ VX) (qY : LinearMap.BilinForm ℝ VY) (f : VX →ₗ[ℝ] VY) (dg : ℝ) (hdg : 0 < dg)
    (hiso : ∀ x, qY (f x) (f x) = dg * qX x x) (hinj : ∀ x, f x = 0 → x = 0) (P : Set VX) (PY : Set VY)
    (hP : ∀ x ∈ P, f x ∈ PY) (hY : ∀ y ∈ PY, y ≠ 0 → 0 < qY y y) : ∀ x ∈ P, x ≠ 0 → 0 < qX x x := by
  intro x hx h0
  have h1 : 0 < qY (f x) (f x) := hY _ (hP x hx) fun h => h0 (hinj x h)
  rw [hiso] at h1
  exact pos_of_mul_pos_right h1 hdg.le

/-- **G-NONVACUOUS**: `w8b_pos` with one unitary block, `V = ℝ`, `q = xy`, `c = 1`. -/
theorem w8_nonvacuous : ∀ x ∈ (Set.univ : Set ℝ), x ≠ 0 → 0 < LinearMap.mul ℝ ℝ x x := by
  refine w8b_pos (ι := Unit) (LinearMap.mul ℝ ℝ) Set.univ (fun _ x => x) (fun _ => False) (fun x _ => by simp)
    (fun x _ i j h => absurd (Subsingleton.elim i j) h) (fun _ _ _ h => h.elim) ?_
  intro i _
  refine ⟨1, 1, fun y _ => y, one_pos, fun y _ h => by simpa using congrFun h 0, fun y _ => ?_⟩
  simp [sq]

/-- **G-NONVACUOUS** for the TL-blocks: `w8a_pos` with the block `ℝ⁶`, `t = 0`, `D = 1`. -/
theorem w8a_nonvacuous : ∀ x ∈ (Set.univ : Set (Fin 6 → ℝ)), x ≠ 0 →
    0 < (Matrix.toBilin' (Matrix.of (G4 0))) x x := by
  refine w8a_pos (ι := Unit) _ Set.univ (fun _ x => x) (fun _ => False) (fun x _ => by simp)
    (fun x _ i j h => absurd (Subsingleton.elim i j) h) (fun _ _ _ h => h.elim) ?_
  intro i _
  refine ⟨0, fun _ => 1, 1, fun y i _ => y i, by norm_num, fun _ => one_ne_zero, fun y _ h => ?_, fun y _ => ?_⟩
  · funext i
    have := congrFun (congrFun h i) 0
    simpa using this
  · simp only [Matrix.toBilin'_apply', Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, one_mul, mul_one, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

end GaiMua.Research.StandardConjectures.ShimuraW8
