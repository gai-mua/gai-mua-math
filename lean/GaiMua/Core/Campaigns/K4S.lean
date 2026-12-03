module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Field.ZMod
public import GaiMua.Core.Method.Transfer

/-!
# Campaign K4-S: the sign-only identity of the path quadric (research line of the Riemann hypothesis, M2.6)

Our own mathematical starting point (the external note is a lossy summary and is not followed): let `q` be prime,
`t : 𝔽_q → ℂ`, and `Q(x) = x₀x₁ + x₁x₂ + … + x_{k−1}x_k` in `k + 1` variables. Summing `t(x₀)⋯t(x_k) e_q(h Q(x))` over
`h` first gives `q N`, where `N` sums the weights over the zeros of `Q`; the term `h = 0` is `M^{k+1}` with `M = Σ t`;
the rest is `R`.

* **S1** `identity` — `q N = M^{k+1} + R`, for every prime `q`, every `k`, every `t`.
* `U_spec`, `T_eq_sum_U` — the transfer recursion: summing over the first variable is a Fourier transform, so the sum
  `T_h` for `h ≠ 0` is `Σ_y U_k(y)` with `U₀ = t` and `U_{j+1} = t · K_h U_j`, `K_h v(y) = Σ_z e(h y z) v(z)`.
* **S2** `T_bound`, `R_bound` — iterated Parseval: `‖K_h v‖₂² = q ‖v‖₂²` (`K_parseval`, from
  `GaiMua.Method.Transfer.parseval_dilate`), so with `|t| ≤ B`, in `k + 2` variables,
  `|T_h|² ≤ ‖t‖₂⁴ B^{2k} q^{k+1}` and `|R|² ≤ (q − 1)² ‖t‖₂⁴ B^{2k} q^{k+1}`: square-root quality.
* **S4** exact cases — `R_one`: for `t ≡ 1`, `R = (q − 1) q^{⌈(k+1)/2⌉}`, positive, and the bound of S2 is attained
  when the number of variables is odd; `R_punctured`: for `t = 1 − δ₀`, `t` is an eigenvector of every transfer
  `t · K_h` with eigenvalue `−1`, and `R = (−1)^k (q − 1)²`.
* **S3** `count`, `count_eq` — a kernel-computable count of the solutions in `A^{k+1}` (`A` a set), equal to `N` for the
  indicator of `A`; the finite instances are certified by the kernel (`GaiMua.Core.Campaigns.K4SInstances`).
-/

@[expose] public section

open Finset ZMod

namespace GaiMua.Campaigns.K4S

variable {q : ℕ} [hq : Fact q.Prime]

instance : NeZero q := ⟨hq.out.ne_zero⟩

/-- The additive character `a ↦ e^{2πi a/q}`. -/
noncomputable def ψ (a : ZMod q) : ℂ := stdAddChar a

/-- The path quadric `x₀x₁ + x₁x₂ + … + x_{k−1}x_k` in `k + 1` variables. -/
def pathQ : (k : ℕ) → (Fin (k + 1) → ZMod q) → ZMod q
  | 0, _ => 0
  | k + 1, x => x 0 * x 1 + pathQ k (Fin.tail x)

theorem pathQ_cons (k : ℕ) (a : ZMod q) (x : Fin (k + 1) → ZMod q) :
    pathQ (k + 1) (Fin.cons a x : Fin (k + 2) → ZMod q) = a * x 0 + pathQ k x := by
  simp [pathQ, Fin.tail_cons]

def weight {R : Type*} [CommMonoid R] (t : ZMod q → R) {k : ℕ} (x : Fin (k + 1) → ZMod q) : R := ∏ i, t (x i)

omit hq in
theorem weight_cons {R : Type*} [CommMonoid R] (t : ZMod q → R) (k : ℕ) (a : ZMod q) (x : Fin (k + 1) → ZMod q) :
    weight t (Fin.cons a x : Fin (k + 2) → ZMod q) = t a * weight t x := by
  simp [weight, Fin.prod_univ_succ]

/-- `N`: the weighted number of zeros of `Q`. -/
noncomputable def N (t : ZMod q → ℂ) (k : ℕ) : ℂ := ∑ x : Fin (k + 1) → ZMod q, if pathQ k x = 0 then weight t x else 0

noncomputable def M (t : ZMod q → ℂ) : ℂ := ∑ a, t a

noncomputable def T (t : ZMod q → ℂ) (k : ℕ) (h : ZMod q) : ℂ :=
  ∑ x : Fin (k + 1) → ZMod q, weight t x * ψ (h * pathQ k x)

noncomputable def R (t : ZMod q → ℂ) (k : ℕ) : ℂ := ∑ h ∈ univ.erase 0, T t k h

/-! ## S1: the identity -/

theorem T_zero (t : ZMod q → ℂ) (k : ℕ) : T t k 0 = M t ^ (k + 1) := by
  simp only [T, zero_mul, ψ, AddChar.map_zero_eq_one, mul_one, weight, M]
  have : ∏ _i : Fin (k + 1), ∑ a, t a = ∑ x : Fin (k + 1) → ZMod q, ∏ i, t (x i) := by
    rw [Finset.prod_univ_sum]; simp
  rw [← this, Finset.prod_const, card_univ, Fintype.card_fin]

/-- **S1.** `q N = M^{k+1} + R`. -/
@[gaimua_req "GM-MCL-024"]
theorem identity (t : ZMod q → ℂ) (k : ℕ) : (q : ℂ) * N t k = M t ^ (k + 1) + R t k := by
  have hsum : ∑ h, T t k h = q * N t k := by
    simp only [T, N]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
    simp only [ψ]
    rw [Method.Transfer.orthogonality]
    split_ifs <;> ring
  rw [← hsum, ← Finset.add_sum_erase univ _ (mem_univ 0), T_zero]
  rfl

/-! ## The transfer recursion -/

/-- A sum over `k + 2` variables is a sum over the first variable and the other `k + 1`. -/
theorem sum_cons {A : Type*} [AddCommMonoid A] (k : ℕ) (f : (Fin (k + 2) → ZMod q) → A) :
    ∑ y, f y = ∑ a, ∑ x : Fin (k + 1) → ZMod q, f (Fin.cons a x) := by
  rw [← (Fin.consEquiv fun _ => ZMod q).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Grouping a sum by the value of the first variable. -/
theorem sum_fiber {A : Type*} [CommSemiring A] (k : ℕ) (g : ZMod q → A) (F : (Fin (k + 1) → ZMod q) → A) :
    ∑ x, g (x 0) * F x = ∑ z, g z * ∑ x, (if x 0 = z then F x else 0) := by
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- The transfer operator `K_h v(y) = Σ_z e(h y z) v(z)`. -/
noncomputable def K (h : ZMod q) (v : ZMod q → ℂ) (y : ZMod q) : ℂ := ∑ z, ψ (h * y * z) * v z

/-- `U₀ = t`, `U_{j+1} = t · K_h U_j`. -/
noncomputable def U (t : ZMod q → ℂ) (h : ZMod q) : ℕ → ZMod q → ℂ
  | 0 => t
  | k + 1 => fun y => t y * K h (U t h k) y

theorem U_spec (t : ZMod q → ℂ) (h : ZMod q) : ∀ (k : ℕ) (z : ZMod q),
    ∑ x : Fin (k + 1) → ZMod q, (if x 0 = z then weight t x * ψ (h * pathQ k x) else 0) = U t h k z
  | 0, z => by
    rw [← (Equiv.funUnique (Fin 1) (ZMod q)).symm.sum_comp]
    simp [pathQ, weight, U, ψ, Equiv.funUnique]
  | k + 1, z => by
    rw [sum_cons]
    simp only [Fin.cons_zero, weight_cons, pathQ_cons]
    rw [Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true, U, K]
    have : ∀ x : Fin (k + 1) → ZMod q, t z * weight t x * ψ (h * (z * x 0 + pathQ k x)) =
        t z * (ψ (h * z * x 0) * (weight t x * ψ (h * pathQ k x))) := by
      intro x
      simp only [ψ, mul_add, AddChar.map_add_eq_mul, mul_assoc]
      ring
    simp only [this, ← Finset.mul_sum]
    congr 1
    rw [sum_fiber k (fun w => ψ (h * z * w)) (fun x => weight t x * ψ (h * pathQ k x))]
    exact Finset.sum_congr rfl fun w _ => by rw [U_spec t h k w]

theorem T_eq_sum_U (t : ZMod q → ℂ) (k : ℕ) (h : ZMod q) : T t k h = ∑ y, U t h k y := by
  have := sum_fiber k (fun _ => (1 : ℂ)) (fun x => weight t x * ψ (h * pathQ k x))
  simp only [one_mul] at this
  rw [T, this]
  exact Finset.sum_congr rfl fun y _ => U_spec t h k y

/-! ## S2: iterated Parseval -/

/-- `‖v‖₂²`. -/
noncomputable def S (v : ZMod q → ℂ) : ℝ := ∑ y, ‖v y‖ ^ 2

theorem K_eq_dft (h : ZMod q) (v : ZMod q → ℂ) (y : ZMod q) : K h v y = 𝓕 v (-h * y) := by
  simp only [K, dft_apply, smul_eq_mul, ψ]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 2
  ring

/-- **Parseval for the transfer operator**: `‖K_h v‖₂² = q ‖v‖₂²` for `h ≠ 0`. -/
@[gaimua_req "GM-MCL-025"]
theorem K_parseval (h : ZMod q) (hh : h ≠ 0) (v : ZMod q → ℂ) : S (K h v) = q * S v := by
  have := Method.Transfer.parseval_dilate v (Units.mk0 (-h) (neg_ne_zero.2 hh))
  simp only [Units.val_mk0] at this
  simp only [S, K_eq_dft]
  exact this

theorem U_norm (t : ZMod q → ℂ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ a, ‖t a‖ ≤ B) (h : ZMod q) (hh : h ≠ 0) :
    ∀ k, S (U t h k) ≤ (B ^ 2 * q) ^ k * S t
  | 0 => by simp [U]
  | k + 1 => by
    have ih := U_norm t B hB0 hB h hh k
    have step : S (U t h (k + 1)) ≤ B ^ 2 * S (K h (U t h k)) := by
      simp only [S, U, norm_mul, mul_pow, Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB y) 2) (sq_nonneg _)
    rw [K_parseval h hh] at step
    calc S (U t h (k + 1)) ≤ B ^ 2 * (q * S (U t h k)) := step
      _ ≤ B ^ 2 * (q * ((B ^ 2 * q) ^ k * S t)) := by gcongr
      _ = (B ^ 2 * q) ^ (k + 1) * S t := by ring

theorem norm_sum_mul_sq (a b : ZMod q → ℂ) : ‖∑ y, a y * b y‖ ^ 2 ≤ S a * S b := by
  have h1 : ‖∑ y, a y * b y‖ ≤ ∑ y, ‖a y‖ * ‖b y‖ := (norm_sum_le _ _).trans (le_of_eq (by simp))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun y => ‖a y‖) (fun y => ‖b y‖)
  calc ‖∑ y, a y * b y‖ ^ 2 ≤ (∑ y, ‖a y‖ * ‖b y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ S a * S b := h2

/-- **S2, one frequency.** In `k + 2` variables, `|T_h|² ≤ ‖t‖₂⁴ B^{2k} q^{k+1}` for `h ≠ 0` and `|t| ≤ B`. -/
@[gaimua_req "GM-MCL-025"]
theorem T_bound (t : ZMod q → ℂ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ a, ‖t a‖ ≤ B) (h : ZMod q) (hh : h ≠ 0) (k : ℕ) :
    ‖T t (k + 1) h‖ ^ 2 ≤ S t ^ 2 * B ^ (2 * k) * q ^ (k + 1) := by
  rw [T_eq_sum_U]
  simp only [U]
  have hcs := norm_sum_mul_sq t (K h (U t h k))
  rw [K_parseval h hh] at hcs
  have hu := U_norm t B hB0 hB h hh k
  have hS : 0 ≤ S t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ‖∑ y, t y * K h (U t h k) y‖ ^ 2 ≤ S t * (q * S (U t h k)) := hcs
    _ ≤ S t * (q * ((B ^ 2 * q) ^ k * S t)) := by gcongr
    _ = S t ^ 2 * B ^ (2 * k) * q ^ (k + 1) := by ring

/-- **S2.** `|R|² ≤ (q − 1)² ‖t‖₂⁴ B^{2k} q^{k+1}` in `k + 2` variables. -/
@[gaimua_req "GM-MCL-025"]
theorem R_bound (t : ZMod q → ℂ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ a, ‖t a‖ ≤ B) (k : ℕ) :
    ‖R t (k + 1)‖ ^ 2 ≤ ((q : ℝ) - 1) ^ 2 * (S t ^ 2 * B ^ (2 * k) * q ^ (k + 1)) := by
  set C := S t ^ 2 * B ^ (2 * k) * q ^ (k + 1)
  have hcard : ((univ.erase (0 : ZMod q)).card : ℝ) = q - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card, Nat.cast_sub hq.out.one_le, Nat.cast_one]
  have h1 : ‖R t (k + 1)‖ ≤ ∑ h ∈ univ.erase 0, ‖T t (k + 1) h‖ := norm_sum_le _ _
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (univ.erase (0 : ZMod q)) (fun _ => (1 : ℝ)) (fun h => ‖T t (k + 1) h‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
  have h3 : ∑ h ∈ univ.erase (0 : ZMod q), ‖T t (k + 1) h‖ ^ 2 ≤ ((q : ℝ) - 1) * C := by
    calc ∑ h ∈ univ.erase (0 : ZMod q), ‖T t (k + 1) h‖ ^ 2 ≤ ∑ _h ∈ univ.erase (0 : ZMod q), C :=
          Finset.sum_le_sum fun h hm => T_bound t B hB0 hB h (ne_of_mem_erase hm) k
      _ = ((q : ℝ) - 1) * C := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have := hq.out.one_le; exact sub_nonneg.2 (by exact_mod_cast this)
  calc ‖R t (k + 1)‖ ^ 2 ≤ (∑ h ∈ univ.erase 0, ‖T t (k + 1) h‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ ((univ.erase (0 : ZMod q)).card : ℝ) * ∑ h ∈ univ.erase (0 : ZMod q), ‖T t (k + 1) h‖ ^ 2 := h2
    _ ≤ ((q : ℝ) - 1) * (((q : ℝ) - 1) * C) := by rw [hcard]; exact mul_le_mul_of_nonneg_left h3 hq1
    _ = ((q : ℝ) - 1) ^ 2 * C := by ring

/-! ## S4: the exact cases -/

theorem sum_ψ_mul (h y : ZMod q) : ∑ z, ψ (h * y * z) = if h * y = 0 then (q : ℂ) else 0 := by
  rw [← Method.Transfer.orthogonality (h * y)]
  exact Finset.sum_congr rfl fun z _ => by simp only [ψ]; ring_nf

theorem K_const (h : ZMod q) (hh : h ≠ 0) (c : ℂ) (y : ZMod q) :
    K h (fun _ => c) y = if y = 0 then (q : ℂ) * c else 0 := by
  simp only [K, ← Finset.sum_mul, sum_ψ_mul, mul_eq_zero, hh, false_or]
  split_ifs <;> simp

theorem K_delta (h : ZMod q) (c : ℂ) (y : ZMod q) : K h (fun z => if z = 0 then c else 0) y = c := by
  simp [K, ψ]

/-- For `t ≡ 1`: `U_{2j} ≡ q^j` and `U_{2j+1} = q^{j+1} δ₀`. -/
theorem U_one (h : ZMod q) (hh : h ≠ 0) : ∀ j,
    U (fun _ => 1) h (2 * j) = (fun _ => (q : ℂ) ^ j) ∧
      U (fun _ => 1) h (2 * j + 1) = fun y => if y = 0 then (q : ℂ) ^ (j + 1) else 0
  | 0 => by
    refine ⟨rfl, funext fun y => ?_⟩
    simp only [U, one_mul, K_const h hh, mul_one, zero_add, pow_one]
  | j + 1 => by
    obtain ⟨_, h1⟩ := U_one h hh j
    have h2 : U (fun _ => 1) h (2 * (j + 1)) = fun _ => (q : ℂ) ^ (j + 1) := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring]
      funext y
      simp only [U, one_mul] at h1 ⊢
      rw [h1, K_delta]
    refine ⟨h2, funext fun y => ?_⟩
    rw [show 2 * (j + 1) + 1 = 2 * (j + 1) + 1 by rfl]
    simp only [U, one_mul]
    rw [h2, K_const h hh]
    split_ifs <;> ring

/-- `T_h = q^{⌈(k+1)/2⌉}` for `t ≡ 1` and `h ≠ 0` (`k + 1` variables). -/
theorem T_one (h : ZMod q) (hh : h ≠ 0) (k : ℕ) : T (fun _ => 1) k h = (q : ℂ) ^ ((k + 2) / 2) := by
  rw [T_eq_sum_U]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [(U_one h hh j).1, Finset.sum_const, card_univ, ZMod.card, nsmul_eq_mul, show (2 * j + 2) / 2 = j + 1 by omega,
      pow_succ]
    ring
  · rw [(U_one h hh j).2, Finset.sum_ite_eq' univ (0 : ZMod q), ite_eq_left (mem_univ _),
      show (2 * j + 1 + 2) / 2 = j + 1 by omega]

/-- **S4, `t ≡ 1`.** `R = (q − 1) q^{⌈(k+1)/2⌉}`: positive, of square-root quality, and equal to the bound of S2
when the number of variables is odd. -/
@[gaimua_req "GM-MCL-026"]
theorem R_one (k : ℕ) : R (fun _ : ZMod q => (1 : ℂ)) k = ((q : ℂ) - 1) * (q : ℂ) ^ ((k + 2) / 2) := by
  rw [R, Finset.sum_congr rfl fun (h : ZMod q) hm => T_one h (ne_of_mem_erase hm) k, Finset.sum_const,
    card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub hq.out.one_le, Nat.cast_one]

/-- The indicator of `𝔽_q^×`. -/
def punctured (a : ZMod q) : ℂ := if a = 0 then 0 else 1

theorem K_punctured (h : ZMod q) (hh : h ≠ 0) (y : ZMod q) :
    K h (punctured : ZMod q → ℂ) y = (if y = 0 then (q : ℂ) else 0) - 1 := by
  have hsplit : (punctured : ZMod q → ℂ) = fun z : ZMod q => (1 : ℂ) - (if z = 0 then 1 else 0) := by
    funext z; simp only [punctured]; split_ifs <;> simp
  have hK : K h (fun z : ZMod q => (1 : ℂ) - (if z = 0 then 1 else 0)) y =
      K h (fun _ => 1) y - K h (fun z => if z = 0 then 1 else 0) y := by
    simp only [K, mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, hK, K_const h hh, K_delta, mul_one]

/-- `t = 1 − δ₀` is an eigenvector of `t · K_h` with eigenvalue `−1`: `U_j = (−1)^j t`. -/
theorem U_punctured (h : ZMod q) (hh : h ≠ 0) :
    ∀ j, U (punctured : ZMod q → ℂ) h j = fun y => (-1 : ℂ) ^ j * punctured y
  | 0 => by funext y; simp [U]
  | j + 1 => by
    funext y
    have ih := U_punctured h hh j
    simp only [U]
    rw [ih]
    have : K h (fun y => (-1 : ℂ) ^ j * punctured y) y = (-1) ^ j * K h (punctured : ZMod q → ℂ) y := by
      simp only [K, Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    rw [this, K_punctured h hh]
    simp only [punctured]
    split_ifs <;> ring

/-- **S4, `t = 1 − δ₀`.** `R = (−1)^k (q − 1)²` in `k + 1` variables. -/
@[gaimua_req "GM-MCL-026"]
theorem R_punctured (k : ℕ) : R (punctured : ZMod q → ℂ) k = (-1 : ℂ) ^ k * ((q : ℂ) - 1) ^ 2 := by
  have hT : ∀ h ∈ univ.erase (0 : ZMod q), T (punctured : ZMod q → ℂ) k h = (-1 : ℂ) ^ k * ((q : ℂ) - 1) := by
    intro h hm
    rw [T_eq_sum_U, U_punctured h (ne_of_mem_erase hm) k, ← Finset.mul_sum]
    congr 1
    simp only [punctured]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_ne' univ (0 : ZMod q), card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
      Nat.cast_sub hq.out.one_le, Nat.cast_one]
  rw [R, Finset.sum_congr rfl hT, Finset.sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
    nsmul_eq_mul, Nat.cast_sub hq.out.one_le, Nat.cast_one]
  ring

/-! ## The sign-only one-sided bound -/

/-- **The sign.** A nonnegative weight makes `N ≥ 0`, so `R ≥ −M^{k+1}`: a one-sided bound from the sign alone. -/
@[gaimua_req "GM-MCL-026"]
theorem R_ge (t : ZMod q → ℝ) (ht : ∀ a, 0 ≤ t a) (k : ℕ) :
    -(M (fun a => (t a : ℂ))).re ^ (k + 1) ≤ (R (fun a => (t a : ℂ)) k).re := by
  have hid := identity (fun a => (t a : ℂ)) k
  have hN : 0 ≤ (N (fun a => (t a : ℂ)) k).re := by
    simp only [N, Complex.re_sum]
    refine Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · simp only [weight, ← Complex.ofReal_prod, Complex.ofReal_re]
      exact Finset.prod_nonneg fun i _ => ht _
    · simp
  have hM : M (fun a => (t a : ℂ)) = ((∑ a, t a : ℝ) : ℂ) := by simp [M]
  have hre := congrArg Complex.re hid
  have e1 : ((q : ℂ) * N (fun a => (t a : ℂ)) k).re = (q : ℝ) * (N (fun a => (t a : ℂ)) k).re := by
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
  rw [e1, Complex.add_re, hM, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  rw [hM, Complex.ofReal_re]
  have : (0 : ℝ) ≤ (q : ℝ) * (N (fun a => (t a : ℂ)) k).re := mul_nonneg (Nat.cast_nonneg _) hN
  linarith

/-! ## S3: a kernel-computable count -/

/-- `G k z v`: the number of `x ∈ A^{k+1}` with `x₀ = z` and `Q(x) = v`. -/
def G (A : Finset (ZMod q)) : ℕ → ZMod q → ZMod q → ℕ
  | 0, z, v => if z ∈ A ∧ v = 0 then 1 else 0
  | k + 1, a, v => if a ∈ A then ∑ z, G A k z (v - a * z) else 0

/-- The number of zeros of `Q` in `A^{k+1}`. -/
def count (A : Finset (ZMod q)) (k : ℕ) : ℕ := ∑ z, G A k z 0

def ind (A : Finset (ZMod q)) (a : ZMod q) : ℕ := if a ∈ A then 1 else 0

theorem G_spec (A : Finset (ZMod q)) : ∀ (k : ℕ) (z v : ZMod q),
    ∑ x : Fin (k + 1) → ZMod q, (if x 0 = z ∧ pathQ k x = v then weight (ind A) x else 0) = G A k z v
  | 0, z, v => by
    rw [← (Equiv.funUnique (Fin 1) (ZMod q)).symm.sum_comp]
    simp only [Equiv.funUnique, pathQ, weight, G, ind]
    rw [Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
    have hc : ((0 : ZMod q) = v) ↔ (v = 0) := eq_comm
    simp only [hc]
    by_cases hz : z ∈ A <;> by_cases hv : v = 0 <;> simp [hz, hv]
  | k + 1, a, v => by
    rw [sum_cons]
    simp only [Fin.cons_zero, weight_cons, pathQ_cons]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp only [true_and, G]
    have hrw : ∀ x : Fin (k + 1) → ZMod q, (if a * x 0 + pathQ k x = v then ind A a * weight (ind A) x else 0) =
        ind A a * (if pathQ k x = v - a * x 0 then weight (ind A) x else 0) := by
      intro x
      by_cases h : pathQ k x = v - a * x 0
      · have h' : a * x 0 + pathQ k x = v := by rw [h]; ring
        rw [ite_eq_left h', ite_eq_left h]
      · have h' : ¬ a * x 0 + pathQ k x = v := fun h' => h (by rw [← h']; ring)
        simp only [h, h', ite_false, mul_zero]
    simp only [hrw, ← Finset.mul_sum]
    have hfib : ∑ x : Fin (k + 1) → ZMod q, (if pathQ k x = v - a * x 0 then weight (ind A) x else 0) =
        ∑ z, ∑ x : Fin (k + 1) → ZMod q, (if x 0 = z ∧ pathQ k x = v - a * z then weight (ind A) x else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (x 0) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp
    rw [hfib]
    simp only [G_spec A k]
    by_cases ha : a ∈ A <;> simp [ind, ha]

omit hq in
theorem weight_ind (A : Finset (ZMod q)) {k : ℕ} (x : Fin (k + 1) → ZMod q) :
    ((weight (ind A) x : ℕ) : ℂ) = weight (fun a => if a ∈ A then (1 : ℂ) else 0) x := by
  simp only [weight, ind, Nat.cast_prod, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- **S3, the certificate.** `count A k`, which the kernel computes, is `N` for the indicator of `A`. -/
@[gaimua_req "GM-MCL-027"]
theorem count_eq (A : Finset (ZMod q)) (k : ℕ) :
    (count A k : ℂ) = N (fun a => if a ∈ A then (1 : ℂ) else 0) k := by
  have h := fun z => G_spec A k z 0
  simp only [count, Nat.cast_sum, ← h, N]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (x 0) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [true_and]
  split_ifs <;> simp [weight_ind]

end GaiMua.Campaigns.K4S
