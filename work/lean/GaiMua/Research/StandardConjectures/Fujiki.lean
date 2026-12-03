import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Hodge type in codimension 2 on the divisor-generated part of a fourfold of Fujiki type (M5-5, A2)

Let `X` be a fourfold whose top intersection of divisors has the Fujiki form `∫ D₁D₂D₃D₄ = c · (q₁₂q₃₄ + q₁₃q₂₄ +
q₁₄q₂₃)` for a quadratic form `q` on `NS(X)` and a constant `c > 0` (hyperkähler fourfolds of `K3^[2]` type: `c = 1`
with `∫ D⁴ = 3 q(D)²`). By the Hodge index theorem on divisors, `q` on `NS(X)` has signature `(1, ρ − 1)`; take an
orthogonal basis `e₀ = L` (ample, `q(L) = d₀ > 0`), `e₁, …, e_k` (`q(eᵢ) = dᵢ < 0`). A class in the span of products
of two divisors is `Σ_{a,b} S_ab eₐe_b` with `S` symmetric.

* `I a b c e` — the Fujiki integral of four basis divisors (`c = 1`);
* `Q S` — `∫ (Σ S_ab eₐe_b)²`, the Hodge-type form `(−1)² deg(a² L⁰)` in codimension 2;
* `prim S` — the class is primitive: `L · a = 0`, tested against every divisor (`∫ a · L · e_c = 0`);
* `Q_closed` — `Q S = 2 Σ dₐd_b S_ab² + (Σ dₐ S_aa)²`;
* `prim_off`, `prim_trace` — primitivity forces `S_0c = 0` for `c ≠ 0` and `Σ dₐ S_aa = −2 d₀ S₀₀`;
* `fujiki_hodge` — **`Q` is positive definite on primitive classes**: the Hodge-type standard conjecture in
  codimension 2 holds on the span of products of divisors, in every characteristic.

When `H⁴(X)` is spanned by products of divisor classes — the Hilbert square `S^[2]` of a supersingular K3 surface
in characteristic `p ≥ 3`, where `H⁴ = Sym² H²` and every class of `H²` is algebraic — this is the whole conjecture in
codimension 2 (codimension 1 is the Hodge index theorem). These geometric facts are literature inputs, not proved
here.
-/

namespace GaiMua.Research.StandardConjectures.Fujiki

open Finset

variable {k : ℕ} (d : Fin (k + 1) → ℝ)

/-- The diagonal form `q`. -/
def q (a b : Fin (k + 1)) : ℝ := if a = b then d a else 0

/-- The Fujiki integral of four basis divisors. -/
def I (a b c e : Fin (k + 1)) : ℝ := q d a c * q d b e + q d a e * q d b c + q d a b * q d c e

/-- `∫ (Σ S_ab eₐe_b)²`. -/
def Q (S : Fin (k + 1) → Fin (k + 1) → ℝ) : ℝ := ∑ a, ∑ b, ∑ c, ∑ e, S a b * S c e * I d a b c e

/-- Primitive: `∫ a · L · e_c = 0` for every basis divisor `e_c` (with `L = e₀`). -/
def prim (S : Fin (k + 1) → Fin (k + 1) → ℝ) : Prop := ∀ c, ∑ a, ∑ b, S a b * I d a b 0 c = 0

variable {d}

theorem inner_value (S : Fin (k + 1) → Fin (k + 1) → ℝ) (hS : ∀ a b, S a b = S b a) (a b : Fin (k + 1)) :
    ∑ c, ∑ e, S c e * I d a b c e = 2 * (d a * d b * S a b) + q d a b * ∑ c, d c * S c c := by
  unfold I
  simp only [mul_add, Finset.sum_add_distrib]
  have e1 : ∑ c, ∑ e, S c e * (q d a c * q d b e) = d a * d b * S a b := by
    simp [q, ite_mul, mul_ite, Finset.sum_ite_eq]; ring
  have e2 : ∑ c, ∑ e, S c e * (q d a e * q d b c) = d a * d b * S a b := by
    simp [q, ite_mul, mul_ite, Finset.sum_ite_eq, hS b a]; ring
  have e3 : ∑ c, ∑ e, S c e * (q d a b * q d c e) = q d a b * ∑ c, d c * S c c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [q, mul_ite, Finset.sum_ite_eq]; ring
  rw [e1, e2, e3]; ring

theorem Q_closed (S : Fin (k + 1) → Fin (k + 1) → ℝ) (hS : ∀ a b, S a b = S b a) :
    Q d S = 2 * ∑ a, ∑ b, d a * d b * S a b ^ 2 + (∑ a, d a * S a a) ^ 2 := by
  have hQ : Q d S = ∑ a, ∑ b, S a b * ∑ c, ∑ e, S c e * I d a b c e := by
    unfold Q
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [hQ]
  simp only [inner_value S hS, mul_add, Finset.sum_add_distrib]
  set T := ∑ c, d c * S c c
  have h2 : ∑ a, ∑ b, S a b * (q d a b * T) = T * T := by
    have : ∀ a, ∑ b, S a b * (q d a b * T) = d a * S a a * T := by
      intro a; simp [q, mul_ite, Finset.sum_ite_eq]; ring
    simp only [this, ← Finset.sum_mul]
    rfl
  have h1 : ∑ a, ∑ b, S a b * (2 * (d a * d b * S a b)) = 2 * ∑ a, ∑ b, d a * d b * S a b ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [h1, h2, sq]

theorem prim_value (S : Fin (k + 1) → Fin (k + 1) → ℝ) (hS : ∀ a b, S a b = S b a) (c : Fin (k + 1)) :
    ∑ a, ∑ b, S a b * I d a b 0 c = 2 * d 0 * d c * S 0 c + (if c = 0 then d 0 * ∑ a, d a * S a a else 0) := by
  unfold I q
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 : ∑ a, ∑ b, S a b * ((if a = 0 then d a else 0) * (if b = c then d b else 0)) = d 0 * d c * S 0 c := by
    simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']; ring
  have h2 : ∑ a, ∑ b, S a b * ((if a = c then d a else 0) * (if b = 0 then d b else 0)) = d 0 * d c * S 0 c := by
    simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', hS c 0]; ring
  have h3 : ∑ a, ∑ b, S a b * ((if a = b then d a else 0) * (if (0 : Fin (k + 1)) = c then d 0 else 0)) =
      if c = 0 then d 0 * ∑ a, d a * S a a else 0 := by
    by_cases hc : c = 0
    · subst hc; simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_; ring
    · have : ¬ (0 : Fin (k + 1)) = c := fun h => hc h.symm
      simp [this, hc]
  rw [h1, h2, h3]; ring

/-- **Hodge type in codimension 2 on the divisor-generated part.** -/
theorem fujiki_hodge (hd0 : 0 < d 0) (hdi : ∀ i, i ≠ 0 → d i < 0) (S : Fin (k + 1) → Fin (k + 1) → ℝ)
    (hS : ∀ a b, S a b = S b a) (hp : prim d S) (h0 : ∃ a b, S a b ≠ 0) : 0 < Q d S := by
  have hoff : ∀ c, c ≠ 0 → S 0 c = 0 := by
    intro c hc
    have := hp c
    rw [prim_value S hS c, if_neg hc, add_zero] at this
    have hdc := hdi c hc
    rcases mul_eq_zero.mp this with h | h
    · nlinarith
    · exact h
  have htr : ∑ a, d a * S a a = -2 * d 0 * S 0 0 := by
    have := hp 0
    rw [prim_value S hS 0, if_pos rfl] at this
    have : d 0 * (2 * d 0 * S 0 0 + ∑ a, d a * S a a) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  rw [Q_closed S hS, htr]
  have hterm : ∀ a b, 0 ≤ d a * d b * S a b ^ 2 := by
    intro a b
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb; positivity
    · subst ha; rw [hoff b hb]; simp
    · subst hb; rw [hS a 0, hoff a ha]; simp
    · have := mul_pos_of_neg_of_neg (hdi a ha) (hdi b hb); positivity
  obtain ⟨a, b, hab⟩ := h0
  have hpos : 0 < d a * d b * S a b ^ 2 := by
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb; have := mul_pos hd0 hd0; positivity
    · subst ha; exact absurd (hoff b hb) hab
    · subst hb; exact absurd ((hS a 0).trans (hoff a ha)) hab
    · have := mul_pos_of_neg_of_neg (hdi a ha) (hdi b hb); positivity
  have hsum : 0 < ∑ a, ∑ b, d a * d b * S a b ^ 2 := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hterm a b)
      (Finset.mem_univ a))
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun b _ => hterm a b) (Finset.mem_univ b))
  nlinarith [sq_nonneg (-2 * d 0 * S 0 0)]

/-- **Nonempty instance (G-NONVACUOUS):** `k = 1`, `q = diag(1, −1)`, the class with `S₀₀ = 1/2`, `S₁₁ = 3/2`
(`Σ dₐS_aa = 1/2 − 3/2 = −1 = −2 · 1 · 1/2`) is primitive. -/
theorem fujiki_nonvacuous :
    prim (fun i : Fin 2 => if i = 0 then (1 : ℝ) else -1)
      (fun a b => if a = 0 ∧ b = 0 then 1 / 2 else if a = 1 ∧ b = 1 then 3 / 2 else 0) := by
  intro c
  rw [prim_value _ (fun a b => by fin_cases a <;> fin_cases b <;> simp) c]
  fin_cases c <;> simp [Fin.sum_univ_two] <;> norm_num

/-! ## The signature hypothesis follows from the Hodge index theorem on divisors -/

theorem I_neg (d : Fin (k + 1) → ℝ) (a b c e : Fin (k + 1)) : I (fun i => -d i) a b c e = I d a b c e := by
  simp [I, q]; split_ifs <;> ring

theorem Q_neg (d : Fin (k + 1) → ℝ) (S : Fin (k + 1) → Fin (k + 1) → ℝ) : Q (fun i => -d i) S = Q d S := by
  simp only [Q, I_neg]

theorem prim_neg (d : Fin (k + 1) → ℝ) (S : Fin (k + 1) → Fin (k + 1) → ℝ) : prim (fun i => -d i) S ↔ prim d S := by
  simp only [prim, I_neg]

/-- `∫ eᵢ² L² = dᵢ d₀` for `i ≠ 0` (`L = e₀`, orthogonal basis). -/
theorem I_ii00 (d : Fin (k + 1) → ℝ) (i : Fin (k + 1)) (hi : i ≠ 0) : I d i i 0 0 = d i * d 0 := by
  simp [I, q, hi]

/-- **Hodge type in codimension 2 on the divisor-generated part, from the Fujiki relation and the Hodge index
theorem.** No sign of `q` is assumed: the Hodge index theorem on divisors (`∫ D² L² < 0` for `D ≠ 0` numerically
orthogonal to `L`; Segre, Bronowski, Grothendieck, valid in every characteristic) forces `q` to have signature
`(1, ρ − 1)` up to an overall sign, and the Fujiki form does not see that sign. -/
theorem fujiki_hodge_of_index (d : Fin (k + 1) → ℝ) (hd0 : d 0 ≠ 0) (hidx : ∀ i, i ≠ 0 → I d i i 0 0 < 0)
    (S : Fin (k + 1) → Fin (k + 1) → ℝ) (hS : ∀ a b, S a b = S b a) (hp : prim d S) (h0 : ∃ a b, S a b ≠ 0) :
    0 < Q d S := by
  rcases lt_or_gt_of_ne hd0 with hneg | hpos
  · have h' : 0 < (fun i => -d i) 0 := by simp; linarith
    have hdi : ∀ i, i ≠ 0 → (fun i => -d i) i < 0 := by
      intro i hi
      have := hidx i hi
      rw [I_ii00 d i hi] at this
      simp only
      nlinarith
    rw [← Q_neg]
    exact fujiki_hodge h' hdi S hS ((prim_neg d S).mpr hp) h0
  · have hdi : ∀ i, i ≠ 0 → d i < 0 := by
      intro i hi
      have := hidx i hi
      rw [I_ii00 d i hi] at this
      nlinarith
    exact fujiki_hodge hpos hdi S hS hp h0

/-! ## The transcendental block: the arithmetic summit for Fujiki-type fourfolds reduced to a positivity of
endomorphisms

Let the orthogonal basis of `H²` be split into the divisor classes (`isT a = false`, with `e₀ = L`) and a basis of the
transcendental part `T` (`isT a = true`). Algebraic classes of codimension 2 have no mixed block (`NS ⊗ T` carries no
Tate class), so a class is `S` on `Sym² NS` and `R` on `Sym² T`. The Fujiki form gives
`Q = 2 Σ dₐd_b S_ab² + 2 Σ_{T} dₐd_b R_ab² + (tr S + tr R)²`, and primitivity forces `S_0c = 0` and
`tr S + tr R = −2 d₀ S₀₀`. The middle term `⟨R, R⟩ = tr((R q_T)²)` is the trace form of the `q`-self-adjoint endomorphism
of `T` attached to `R`: on `S × S` for a K3 surface `S` it is the Hodge-type form of `S × S` on `T(S) ⊗ T(S)`.

* `fujiki_hodge_full` — **if `⟨R, R⟩ > 0` for every nonzero transcendental block of an algebraic class (and `≥ 0`
  always), the Hodge-type form is positive definite on all primitive algebraic classes of codimension 2.** -/

/-- **Hodge type in codimension 2 for a Fujiki-type fourfold, reduced to the transcendental block.** -/
theorem fujiki_hodge_full (hd0 : 0 < d 0) (isT : Fin (k + 1) → Bool) (h0T : isT 0 = false)
    (hdNS : ∀ i, i ≠ 0 → isT i = false → d i < 0) (S : Fin (k + 1) → Fin (k + 1) → ℝ) (hS : ∀ a b, S a b = S b a)
    (hmix : ∀ a b, isT a ≠ isT b → S a b = 0)
    (hR0 : 0 ≤ ∑ a, ∑ b, (if isT a = true ∧ isT b = true then d a * d b * S a b ^ 2 else 0))
    (hR : (∃ a b, isT a = true ∧ isT b = true ∧ S a b ≠ 0) →
      0 < ∑ a, ∑ b, (if isT a = true ∧ isT b = true then d a * d b * S a b ^ 2 else 0))
    (hp : prim d S) (h0 : ∃ a b, S a b ≠ 0) : 0 < Q d S := by
  have hoff : ∀ c, c ≠ 0 → S 0 c = 0 := by
    intro c hc
    by_cases hcT : isT c = true
    · exact hmix 0 c (by rw [h0T, hcT]; decide)
    · have := hp c
      rw [prim_value S hS c, if_neg hc, add_zero] at this
      have hdc := hdNS c hc (by simpa using hcT)
      rcases mul_eq_zero.mp this with h | h
      · nlinarith
      · exact h
  have htr : ∑ a, d a * S a a = -2 * d 0 * S 0 0 := by
    have := hp 0
    rw [prim_value S hS 0, if_pos rfl] at this
    have : d 0 * (2 * d 0 * S 0 0 + ∑ a, d a * S a a) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  rw [Q_closed S hS, htr]
  -- split the double sum into the transcendental block and the rest
  have hsplit : ∑ a, ∑ b, d a * d b * S a b ^ 2 =
      (∑ a, ∑ b, (if isT a = true ∧ isT b = true then d a * d b * S a b ^ 2 else 0)) +
      ∑ a, ∑ b, (if isT a = true ∧ isT b = true then 0 else d a * d b * S a b ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  have hNS : ∀ a b, 0 ≤ (if isT a = true ∧ isT b = true then 0 else d a * d b * S a b ^ 2) := by
    intro a b
    split_ifs with h
    · exact le_refl 0
    · by_cases hab : isT a = isT b
      · have ha : isT a = false := by
          by_contra ha; exact h ⟨by simpa using ha, by rw [← hab]; simpa using ha⟩
        have hb : isT b = false := by rw [← hab]; exact ha
        by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
        · subst ha0; subst hb0; positivity
        · subst ha0; rw [hoff b hb0]; simp
        · subst hb0; rw [hS a 0, hoff a ha0]; simp
        · have := mul_pos_of_neg_of_neg (hdNS a ha0 ha) (hdNS b hb0 hb); positivity
      · rw [hmix a b hab]; simp
  have hNSsum : 0 ≤ ∑ a, ∑ b, (if isT a = true ∧ isT b = true then 0 else d a * d b * S a b ^ 2) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hNS a b
  rw [hsplit]
  obtain ⟨a, b, hab⟩ := h0
  by_cases hT : isT a = true ∧ isT b = true
  · have := hR ⟨a, b, hT.1, hT.2, hab⟩
    nlinarith [sq_nonneg (-2 * d 0 * S 0 0)]
  · have hpos : 0 < (if isT a = true ∧ isT b = true then 0 else d a * d b * S a b ^ 2) := by
      rw [if_neg hT]
      have hsame : isT a = isT b := by
        by_contra hne; exact hab (hmix a b hne)
      have ha : isT a = false := by
        by_contra ha; exact hT ⟨by simpa using ha, by rw [← hsame]; simpa using ha⟩
      have hb : isT b = false := by rw [← hsame]; exact ha
      by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
      · subst ha0; subst hb0; have := mul_pos hd0 hd0; positivity
      · subst ha0; exact absurd (hoff b hb0) hab
      · subst hb0; exact absurd ((hS a 0).trans (hoff a ha0)) hab
      · have := mul_pos_of_neg_of_neg (hdNS a ha0 ha) (hdNS b hb0 hb); positivity
    have hge : (if isT a = true ∧ isT b = true then 0 else d a * d b * S a b ^ 2) ≤
        ∑ a, ∑ b, (if isT a = true ∧ isT b = true then 0 else d a * d b * S a b ^ 2) :=
      le_trans (Finset.single_le_sum (fun b _ => hNS a b) (Finset.mem_univ b))
        (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hNS a b) (Finset.mem_univ a))
    nlinarith [sq_nonneg (-2 * d 0 * S 0 0)]

end GaiMua.Research.StandardConjectures.Fujiki
