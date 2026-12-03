import GaiMua.Research.StandardConjectures.Wick

/-!
# The engine's conjecture C-HR-q^m, proved from the matching-sum definition in every dimension (M5)

The engine (`gaimua.discover.hodge_mine`, worlds created from data, held out 19/19) conjectured that for `F = q^m`
with `q` of signature `(1, r − 1)` the Hodge-type form is positive definite on primitive products of divisors. Its
certificate generator (`tools/m5_certgen.py`) found the closed forms by exact interpolation. Here both are derived
from the definition of the integral as a sum over perfect matchings (`Wick.wick`), and the conjecture is proved for
every `m ≥ 2` (dimension `2m ≥ 4`), codimension 2.

* `P_pt`, `Q_pt` — the integrals `∫ eₐe_b e_c L^{2m−3}` and `∫ eₐe_b e_c e_e L^{2m−4}` in terms of `q`;
* `prim_off` — primitivity forces `S₀c = 0` for `c ≠ 0`; `prim_zero` — and `Σ dₐSₐₐ = −(2m − 2) d₀ S₀₀`;
* `engine_conjecture` — **the Hodge-type form is positive on every nonzero primitive class.**
-/

namespace GaiMua.Research.StandardConjectures.Wick

open Finset List

variable {k : ℕ} (d : Fin (k + 1) → ℝ)

local notation "W" => wick (q d)

theorem P_pt (a b c : Fin (k + 1)) (J : ℕ) :
    W (a :: b :: c :: replicate J 0) =
      (J : ℝ) * W (replicate (J - 1) 0) * (q d a b * q d c 0 + q d a c * q d b 0 + q d a 0 * q d b c) +
        (J : ℝ) * ((J - 1 : ℕ) : ℝ) * ((J - 1 - 1 : ℕ) : ℝ) * W (replicate (J - 1 - 1 - 1) 0) *
          (q d a 0 * q d b 0 * q d c 0) := by
  simp only [w3, w2, w1]
  ring

theorem Q_pt (a b c e : Fin (k + 1)) (j : ℕ) :
    W (a :: b :: c :: e :: replicate j 0) =
      W (replicate j 0) * (q d a b * q d c e + q d a c * q d b e + q d a e * q d b c) +
        (j : ℝ) * ((j - 1 : ℕ) : ℝ) * W (replicate (j - 1 - 1) 0) *
          (q d a b * q d c 0 * q d e 0 + q d a c * q d b 0 * q d e 0 + q d a e * q d b 0 * q d c 0 +
            q d a 0 * q d b c * q d e 0 + q d a 0 * q d b e * q d c 0 + q d a 0 * q d b 0 * q d c e) +
        (j : ℝ) * ((j - 1 : ℕ) : ℝ) * ((j - 1 - 1 : ℕ) : ℝ) * ((j - 1 - 1 - 1 : ℕ) : ℝ) *
          W (replicate (j - 1 - 1 - 1 - 1) 0) * (q d a 0 * q d b 0 * q d c 0 * q d e 0) := by
  simp only [w4, w3, w2, w1]
  ring

/-! ## Sums over the indices -/

section Sums

variable (S : Fin (k + 1) → Fin (k + 1) → ℝ)

theorem s_ab : ∑ a, ∑ b, S a b * q d a b = ∑ a, d a * S a a := by
  simp only [q, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem s_00 : ∑ a, ∑ b, S a b * (q d a 0 * q d b 0) = d 0 * d 0 * S 0 0 := by
  simp only [q, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem s_ac_b0 (c : Fin (k + 1)) : ∑ a, ∑ b, S a b * (q d a c * q d b 0) = d c * d 0 * S c 0 := by
  simp only [q, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem s_a0_bc (c : Fin (k + 1)) : ∑ a, ∑ b, S a b * (q d a 0 * q d b c) = d 0 * d c * S 0 c := by
  simp only [q, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem s_factor (f g : Fin (k + 1) → Fin (k + 1) → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ e, S a b * S c e * (f a b * g c e) =
      (∑ a, ∑ b, S a b * f a b) * ∑ c, ∑ e, S c e * g c e := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem s_ac_be : ∑ a, ∑ b, ∑ c, ∑ e, S a b * S c e * (q d a c * q d b e) =
    ∑ a, ∑ b, d a * d b * S a b * S a b := by
  simp only [q, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem s_ae_bc (hS : ∀ a b, S a b = S b a) : ∑ a, ∑ b, ∑ c, ∑ e, S a b * S c e * (q d a e * q d b c) =
    ∑ a, ∑ b, d a * d b * S a b * S a b := by
  simp only [q, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hS b a]; ring

theorem s_four0 : ∑ a, ∑ b, ∑ c, ∑ e, S a b * S c e * (q d a 0 * q d b 0 * q d c 0 * q d e 0) =
    d 0 ^ 4 * S 0 0 * S 0 0 := by
  simp only [q, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- The six terms with two indices sent to `L`, when the class is primitive off the diagonal (`S₀c = 0`, `c ≠ 0`). -/
theorem s_six (hS : ∀ a b, S a b = S b a) (hoff : ∀ c, c ≠ 0 → S 0 c = 0) :
    ∑ a, ∑ b, ∑ c, ∑ e, S a b * S c e *
      (q d a b * q d c 0 * q d e 0 + q d a c * q d b 0 * q d e 0 + q d a e * q d b 0 * q d c 0 +
        q d a 0 * q d b c * q d e 0 + q d a 0 * q d b e * q d c 0 + q d a 0 * q d b 0 * q d c e) =
      2 * (∑ a, d a * S a a) * (d 0 * d 0 * S 0 0) + 4 * (d 0 ^ 3 * S 0 0 * S 0 0) := by
  have hoff' : ∀ a, a ≠ 0 → S a 0 = 0 := fun a ha => (hS a 0).trans (hoff a ha)
  have e1 := s_factor S (q d) (fun c e => q d c 0 * q d e 0)
  have e6 := s_factor S (fun a b => q d a 0 * q d b 0) (q d)
  rw [s_ab, s_00] at e1 e6
  have e2 : ∑ a, ∑ b, ∑ c, ∑ e, S a b * S c e * (q d a c * q d b 0 * q d e 0) = d 0 ^ 3 * S 0 0 * S 0 0 := by
    simp only [q, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_eq_single 0 (fun a _ ha => by rw [hoff' a ha]; ring) (by simp)]
    ring
  have e3 : ∑ a, ∑ b, ∑ c, ∑ e, S a b * S c e * (q d a e * q d b 0 * q d c 0) = d 0 ^ 3 * S 0 0 * S 0 0 := by
    simp only [q, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_eq_single 0 (fun a _ ha => by rw [hoff' a ha]; ring) (by simp)]
    ring
  have e4 : ∑ a, ∑ b, ∑ c, ∑ e, S a b * S c e * (q d a 0 * q d b c * q d e 0) = d 0 ^ 3 * S 0 0 * S 0 0 := by
    simp only [q, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_eq_single 0 (fun a _ ha => by rw [hoff a ha]; ring) (by simp)]
    ring
  have e5 : ∑ a, ∑ b, ∑ c, ∑ e, S a b * S c e * (q d a 0 * q d b e * q d c 0) = d 0 ^ 3 * S 0 0 * S 0 0 := by
    simp only [q, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_eq_single 0 (fun a _ ha => by rw [hoff a ha]; ring) (by simp)]
    ring
  have split : ∀ a b c e, S a b * S c e *
      (q d a b * q d c 0 * q d e 0 + q d a c * q d b 0 * q d e 0 + q d a e * q d b 0 * q d c 0 +
        q d a 0 * q d b c * q d e 0 + q d a 0 * q d b e * q d c 0 + q d a 0 * q d b 0 * q d c e) =
      S a b * S c e * (q d a b * (q d c 0 * q d e 0)) + S a b * S c e * (q d a c * q d b 0 * q d e 0) +
        S a b * S c e * (q d a e * q d b 0 * q d c 0) + S a b * S c e * (q d a 0 * q d b c * q d e 0) +
        S a b * S c e * (q d a 0 * q d b e * q d c 0) + S a b * S c e * (q d a 0 * q d b 0 * q d c e) := by
    intro a b c e; ring
  simp only [split, Finset.sum_add_distrib]
  rw [e1, e2, e3, e4, e5, e6]
  ring

end Sums

/-! ## The relations between the integrals of powers of `L` -/

theorem rel_C2 (n : ℕ) :
    (2 * n : ℝ) * ((2 * n - 1 : ℕ) : ℝ) * W (replicate (2 * n - 1 - 1) 0) * d 0 =
      (2 * n : ℝ) * W (replicate (2 * n) 0) := by
  rcases n with _ | p
  · simp
  · rw [show 2 * (p + 1) - 1 = 2 * p + 1 by omega, show 2 * p + 1 - 1 = 2 * p by omega,
      show 2 * (p + 1) = 2 * p + 2 by ring]
    have := R_rec d (2 * p)
    simp only [R] at this
    rw [this]
    push_cast
    ring

theorem rel_C4 (n : ℕ) :
    (2 * n : ℝ) * ((2 * n - 1 : ℕ) : ℝ) * ((2 * n - 1 - 1 : ℕ) : ℝ) * ((2 * n - 1 - 1 - 1 : ℕ) : ℝ) *
        W (replicate (2 * n - 1 - 1 - 1 - 1) 0) * d 0 ^ 2 =
      (2 * n : ℝ) * (2 * n - 2) * W (replicate (2 * n) 0) := by
  rcases n with _ | _ | p
  · simp
  · simp
  · rw [show 2 * (p + 1 + 1) - 1 = 2 * p + 3 by omega, show 2 * p + 3 - 1 = 2 * p + 2 by omega,
      show 2 * p + 2 - 1 = 2 * p + 1 by omega, show 2 * p + 1 - 1 = 2 * p by omega,
      show 2 * (p + 1 + 1) = 2 * p + 2 + 2 by ring]
    have r1 := R_rec d (2 * p + 2)
    have r2 := R_rec d (2 * p)
    simp only [R] at r1 r2
    rw [r1, r2]
    push_cast
    ring

/-! ## The theorem -/

/-- **The engine's conjecture C-HR-q^m, in every dimension `2m ≥ 4`.** For the world `F = q^m` with `q` diagonal,
`q(L) = d₀ > 0` and `q < 0` on `L^⊥` (the Hodge index theorem on divisors), the Hodge-type form `∫ a² L^{2m−4}` is
positive on every nonzero primitive class `a = Σ S_ab eₐe_b` of codimension 2. The integral is the sum over perfect
matchings (`wick`); nothing else is assumed. -/
theorem engine_conjecture (m : ℕ) (hm : 2 ≤ m) (hd0 : 0 < d 0) (hdi : ∀ i, i ≠ 0 → d i < 0)
    (S : Fin (k + 1) → Fin (k + 1) → ℝ) (hS : ∀ a b, S a b = S b a)
    (hprim : ∀ c, ∑ a, ∑ b, S a b * W (a :: b :: c :: replicate (2 * m - 3) 0) = 0)
    (h0 : ∃ a b, S a b ≠ 0) :
    0 < ∑ a, ∑ b, ∑ c, ∑ e, S a b * S c e * W (a :: b :: c :: e :: replicate (2 * m - 4) 0) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hJ : 2 * (n + 2) - 3 = 2 * n + 1 := by omega
  have hj : 2 * (n + 2) - 4 = 2 * n := by omega
  rw [hJ] at hprim
  rw [hj]
  have hρpos : 0 < W (replicate (2 * n) 0) := R_pos d hd0 n
  -- the primitivity functionals
  have hP : ∀ c, ∑ a, ∑ b, S a b * W (a :: b :: c :: replicate (2 * n + 1) 0) =
      ((2 * n + 1 : ℕ) : ℝ) * W (replicate (2 * n) 0) *
          ((∑ a, d a * S a a) * q d c 0 + d c * d 0 * S c 0 + d 0 * d c * S 0 c) +
        ((2 * n + 1 : ℕ) : ℝ) * (2 * n) * W (replicate (2 * n) 0) * (d 0 * S 0 0 * q d c 0) := by
    intro c
    have hpt : ∀ a b, S a b * W (a :: b :: c :: replicate (2 * n + 1) 0) =
        ((2 * n + 1 : ℕ) : ℝ) * W (replicate (2 * n + 1 - 1) 0) *
          ((S a b * q d a b) * q d c 0 + S a b * (q d a c * q d b 0) + S a b * (q d a 0 * q d b c)) +
        ((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 1 - 1 : ℕ) : ℝ) * ((2 * n + 1 - 1 - 1 : ℕ) : ℝ) *
          W (replicate (2 * n + 1 - 1 - 1 - 1) 0) * (S a b * (q d a 0 * q d b 0)) * q d c 0 := by
      intro a b; rw [P_pt]; ring
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hpt a b]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [s_ab, s_ac_b0, s_a0_bc, s_00]
    rw [show 2 * n + 1 - 1 = 2 * n by omega]
    have hc2 := rel_C2 d n
    have hcast : ((2 * n : ℕ) : ℝ) = 2 * n := by push_cast; ring
    rw [hcast]
    linear_combination (((2 * n + 1 : ℕ) : ℝ) * (d 0 * S 0 0 * q d c 0)) * hc2
  have hJpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  have hoff : ∀ c, c ≠ 0 → S 0 c = 0 := by
    intro c hc
    have h := hprim c
    rw [hP c] at h
    simp only [q, if_neg hc, mul_zero, add_zero, zero_add] at h
    rw [hS c 0] at h
    have hdc := hdi c hc
    have hne : ((2 * n + 1 : ℕ) : ℝ) * W (replicate (2 * n) 0) * (2 * (d 0 * d c)) ≠ 0 := by
      have h1 : d 0 * d c < 0 := mul_neg_of_pos_of_neg hd0 hdc
      have h2 : 0 < ((2 * n + 1 : ℕ) : ℝ) * W (replicate (2 * n) 0) := mul_pos hJpos hρpos
      nlinarith
    have : ((2 * n + 1 : ℕ) : ℝ) * W (replicate (2 * n) 0) * (2 * (d 0 * d c)) * S 0 c = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hne
  have htr : ∑ a, d a * S a a = -((2 * n + 2) * d 0 * S 0 0) := by
    have h := hprim 0
    rw [hP 0] at h
    simp only [q, if_pos rfl, ite_true] at h
    have hfac : ((2 * n + 1 : ℕ) : ℝ) * W (replicate (2 * n) 0) * d 0 *
        (∑ a, d a * S a a + (2 * n + 2) * d 0 * S 0 0) = 0 := by linear_combination h
    have hne : ((2 * n + 1 : ℕ) : ℝ) * W (replicate (2 * n) 0) * d 0 ≠ 0 := by positivity
    have := (mul_eq_zero.mp hfac).resolve_left hne
    linarith
  -- the form
  have hpt : ∀ a b c e, S a b * S c e * W (a :: b :: c :: e :: replicate (2 * n) 0) =
      W (replicate (2 * n) 0) * (S a b * S c e * (q d a b * q d c e)) +
        W (replicate (2 * n) 0) * (S a b * S c e * (q d a c * q d b e)) +
        W (replicate (2 * n) 0) * (S a b * S c e * (q d a e * q d b c)) +
        (2 * n : ℝ) * ((2 * n - 1 : ℕ) : ℝ) * W (replicate (2 * n - 1 - 1) 0) * (S a b * S c e *
          (q d a b * q d c 0 * q d e 0 + q d a c * q d b 0 * q d e 0 + q d a e * q d b 0 * q d c 0 +
            q d a 0 * q d b c * q d e 0 + q d a 0 * q d b e * q d c 0 + q d a 0 * q d b 0 * q d c e)) +
        (2 * n : ℝ) * ((2 * n - 1 : ℕ) : ℝ) * ((2 * n - 1 - 1 : ℕ) : ℝ) * ((2 * n - 1 - 1 - 1 : ℕ) : ℝ) *
          W (replicate (2 * n - 1 - 1 - 1 - 1) 0) * (S a b * S c e * (q d a 0 * q d b 0 * q d c 0 * q d e 0)) := by
    intro a b c e
    rw [Q_pt]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun e _ => hpt a b c e]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [s_factor S (q d) (q d), s_ab, s_ac_be, s_ae_bc d S hS, s_six d S hS hoff, s_four0]
  -- the double sum off the row and column of L
  set g : Fin (k + 1) → Fin (k + 1) → ℝ := fun a b => if a = 0 ∨ b = 0 then 0 else d a * d b * S a b * S a b
    with hg
  have hgnn : ∀ a b, 0 ≤ g a b := by
    intro a b
    simp only [hg]
    split_ifs with h
    · exact le_refl 0
    · push Not at h
      have := mul_pos_of_neg_of_neg (hdi a h.1) (hdi b h.2)
      nlinarith [mul_self_nonneg (S a b)]
  have hterm : ∀ a b, d a * d b * S a b * S a b =
      (if a = 0 ∧ b = 0 then d 0 * d 0 * S 0 0 * S 0 0 else 0) + g a b := by
    intro a b
    simp only [hg]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb; simp
    · subst ha
      rw [if_neg (fun h => hb h.2), if_pos (Or.inl rfl), hoff b hb]; ring
    · subst hb
      rw [if_neg (fun h => ha h.1), if_pos (Or.inr rfl), (hS a 0).trans (hoff a ha)]; ring
    · rw [if_neg (fun h => ha h.1), if_neg (fun h => h.elim ha hb)]; ring
  have hSQ : ∑ a, ∑ b, d a * d b * S a b * S a b = d 0 * d 0 * S 0 0 * S 0 0 + ∑ a, ∑ b, g a b := by
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b]
    simp only [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single 0 (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha]) (by simp)]
    rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have hG : 0 ≤ ∑ a, ∑ b, g a b := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hgnn a b
  rw [hSQ, htr]
  have hc2 := rel_C2 d n
  have hc4 := rel_C4 d n
  have hform : W (replicate (2 * n) 0) * ((-((2 * n + 2) * d 0 * S 0 0)) * (-((2 * n + 2) * d 0 * S 0 0))) +
      W (replicate (2 * n) 0) * (d 0 * d 0 * S 0 0 * S 0 0 + ∑ a, ∑ b, g a b) +
      W (replicate (2 * n) 0) * (d 0 * d 0 * S 0 0 * S 0 0 + ∑ a, ∑ b, g a b) +
      (2 * n : ℝ) * ((2 * n - 1 : ℕ) : ℝ) * W (replicate (2 * n - 1 - 1) 0) *
        (2 * (-((2 * n + 2) * d 0 * S 0 0)) * (d 0 * d 0 * S 0 0) + 4 * (d 0 ^ 3 * S 0 0 * S 0 0)) +
      (2 * n : ℝ) * ((2 * n - 1 : ℕ) : ℝ) * ((2 * n - 1 - 1 : ℕ) : ℝ) * ((2 * n - 1 - 1 - 1 : ℕ) : ℝ) *
        W (replicate (2 * n - 1 - 1 - 1 - 1) 0) * (d 0 ^ 4 * S 0 0 * S 0 0) =
      W (replicate (2 * n) 0) * (2 * ∑ a, ∑ b, g a b + (4 * n + 6) * (d 0 * S 0 0) ^ 2) := by
    linear_combination (d 0 * S 0 0 * (2 * (-((2 * n + 2) * d 0 * S 0 0)) + 4 * (d 0 * S 0 0))) * hc2 +
      (d 0 ^ 2 * S 0 0 * S 0 0) * hc4
  rw [hform]
  obtain ⟨a, b, hab⟩ := h0
  by_cases hz : a = 0 ∨ b = 0
  · have h00 : S 0 0 ≠ 0 := by
      rcases hz with rfl | rfl
      · by_cases hb : b = 0
        · subst hb; exact hab
        · exact absurd (hoff b hb) hab
      · by_cases ha : a = 0
        · subst ha; exact hab
        · exact absurd ((hS a 0).trans (hoff a ha)) hab
    have h1 : 0 < (d 0 * S 0 0) ^ 2 := by positivity
    have h46 : (0 : ℝ) < 4 * n + 6 := by positivity
    have h2 := mul_pos h46 h1
    exact mul_pos hρpos (by linarith)
  · push Not at hz
    have hpos : 0 < g a b := by
      simp only [hg]
      rw [if_neg (fun h => h.elim hz.1 hz.2)]
      have h1 := mul_pos_of_neg_of_neg (hdi a hz.1) (hdi b hz.2)
      have h2 : 0 < S a b * S a b := mul_self_pos.mpr hab
      nlinarith
    have hge : g a b ≤ ∑ a, ∑ b, g a b :=
      le_trans (Finset.single_le_sum (fun b _ => hgnn a b) (Finset.mem_univ b))
        (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hgnn a b) (Finset.mem_univ a))
    have h46 : (0 : ℝ) ≤ (4 * n + 6) * (d 0 * S 0 0) ^ 2 := by positivity
    exact mul_pos hρpos (by linarith)

end GaiMua.Research.StandardConjectures.Wick
