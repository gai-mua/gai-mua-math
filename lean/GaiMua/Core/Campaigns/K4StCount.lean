module

public import GaiMua.Core.Campaigns.K4St
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic.NormNum.Prime

/-!
# Campaign K4-St, M4 part: Stepanov's auxiliary space and the point-count inequality (M4-8)

Over `𝔽_p`, `p` an odd prime, let `f` be a polynomial of degree `m`, `c = (p − 1)/2`, `g = f^c`, and
`T = {x ∈ 𝔽_p : g(x) = 1}` — the `x` at which `f(x)` is a nonzero square. Stepanov's auxiliary polynomials are
`P = Σ_{j<J} X^{jp} (r_j + s_j g)` with `deg r_j, deg s_j < K`. This module proves:

* **The derivatives in characteristic `p`** (`iterate_derivative_X_pow_mul_p`): `dᵏ(X^{jp} h) = X^{jp} dᵏh`;
  (`iterate_derivative_pow`): `dᵏ(f^c) = f^{c−k} hₖ` with `deg hₖ ≤ k(m − 1)`, for `k ≤ c`.
* **The evaluation on `T`** (`eval_on_T`): at `x ∈ T`, `f(x)ᵏ (dᵏP)(x) = Rₖ(x)`, where `Rₖ = Σ_j X^j Qₖ(r_j, s_j)` is
  linear in the coefficients; when every `Rₖ` (`k < ℓ`) is the zero polynomial, `P` vanishes to order `ℓ` at every
  point of `T` (`vanishing_on_T`).
* **Stepanov's count** (`stepanov_count'`, the hypothesis corrected): a nonzero candidate exists when the
  conditions are fewer than the candidates, and its multiplicities give `ℓ |T| ≤ D`.
-/

@[expose] public section

open Polynomial

namespace GaiMua.Campaigns.K4StCount

/-! ## The count, asked of the nonzero candidates -/

/-- **Stepanov's inequality**, with the hypothesis a nontrivial instance can meet: the multiplicities are required of
the nonzero candidates only. (`GaiMua.Campaigns.K4St.stepanov_count` asks them of
every candidate of the kernel, the zero candidate included, so it is usable only when `ℓ = 0` or `T = ∅`.) -/
@[gaimua_req "GM-MCL-028"]
theorem stepanov_count' {K : Type*} [Field K] [DecidableEq K] {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (ι : V →ₗ[K] K[X])
    (D : ℕ) (hD : ∀ v, (ι v).natDegree ≤ D) (ev : V →ₗ[K] W) (T : Finset K) (ℓ : ℕ)
    (hev : ∀ v, v ≠ 0 → ev v = 0 → ∀ a ∈ T, ℓ ≤ rootMultiplicity a (ι v))
    (hdim : Module.finrank K W < Module.finrank K V) : ℓ * T.card ≤ D := by
  obtain ⟨v, hv, hz⟩ := K4St.aux_exists ev hdim
  exact (K4St.vanishing_bound (ι v) T ℓ (hev v hv hz)).trans (hD v)

/-- **Why the correction.** The hypothesis of `GaiMua.Campaigns.K4St.stepanov_count` holds only when `ℓ = 0` or `T`
is empty: the zero candidate is in the kernel of every condition map, and its root multiplicities are `0`. -/
@[gaimua_req "GM-MCL-028"]
theorem stepanov_count_vacuous {K : Type*} [Field K] [DecidableEq K] {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (ι : V →ₗ[K] K[X]) (ev : V →ₗ[K] W) (T : Finset K) (ℓ : ℕ)
    (hev : ∀ v, ev v = 0 → ∀ a ∈ T, ℓ ≤ rootMultiplicity a (ι v)) : ℓ = 0 ∨ T = ∅ := by
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ := h.2
  have := hev 0 (map_zero ev) a ha
  rw [map_zero, rootMultiplicity_zero] at this
  exact h.1 (Nat.le_zero.mp this)

/-! ## The derivatives in characteristic `p` -/

variable {p : ℕ} [hp : Fact p.Prime]

theorem derivative_X_pow_mul_p (j : ℕ) (h : (ZMod p)[X]) :
    derivative (X ^ (j * p) * h) = X ^ (j * p) * derivative h := by
  rw [derivative_mul, derivative_X_pow]
  have : ((j * p : ℕ) : ZMod p) = 0 := by push_cast; simp
  simp [this]

/-- **`X^{jp}` passes through every derivative.** -/
theorem iterate_derivative_X_pow_mul_p (j k : ℕ) (h : (ZMod p)[X]) :
    derivative^[k] (X ^ (j * p) * h) = X ^ (j * p) * derivative^[k] h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, derivative_X_pow_mul_p, ih, Function.iterate_succ_apply]

/-- **The derivatives of a power.** For `k ≤ c`, `dᵏ(f^c) = f^{c−k} hₖ` with `deg hₖ ≤ k (deg f − 1)`. -/
theorem iterate_derivative_pow (f : (ZMod p)[X]) (c : ℕ) :
    ∀ k ≤ c, ∃ h : (ZMod p)[X], derivative^[k] (f ^ c) = f ^ (c - k) * h ∧
      h.natDegree ≤ k * (f.natDegree - 1) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨1, by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨h, he, hd⟩ := ih (by omega)
    refine ⟨C ((c - k : ℕ) : ZMod p) * derivative f * h + f * derivative h, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', he, derivative_mul, derivative_pow]
      have e : c - k = (c - (k + 1)) + 1 := by omega
      rw [e, pow_succ]
      simp only [Nat.add_sub_cancel]
      rw [show ((c - (k + 1) + 1 : ℕ) : ZMod p) = ((c - k : ℕ) : ZMod p) by rw [← e]]
      ring
    · have h1 : (C ((c - k : ℕ) : ZMod p) * derivative f * h).natDegree ≤ (k + 1) * (f.natDegree - 1) := by
        refine (natDegree_mul_le).trans ?_
        refine (Nat.add_le_add_right ((natDegree_mul_le).trans (by
          simpa using natDegree_derivative_le f)) _).trans ?_
        nlinarith [hd]
      have h2 : (f * derivative h).natDegree ≤ (k + 1) * (f.natDegree - 1) := by
        by_cases hz : derivative h = 0
        · simp [hz]
        · refine (natDegree_mul_le).trans ?_
          have hdh := natDegree_derivative_le h
          have hpos : 1 ≤ h.natDegree := by
            by_contra hc
            have h0 : h.natDegree = 0 := by omega
            exact hz (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
          -- with `d = k (M − 1)`: `1 ≤ deg h ≤ d` forces `M ≥ 1`, and `M + (d − 1) = d + (M − 1)`
          have hd1 : 1 ≤ k * (f.natDegree - 1) := hpos.trans hd
          have hM : 1 ≤ f.natDegree := by
            rcases Nat.eq_zero_or_pos (f.natDegree - 1) with h0 | h0
            · rw [h0, mul_zero] at hd1; omega
            · omega
          have e : (k + 1) * (f.natDegree - 1) = k * (f.natDegree - 1) + (f.natDegree - 1) := by ring
          rw [e]
          omega
      exact (natDegree_add_le _ _).trans (max_le h1 h2)

/-! ## The explicit cofactors, and the evaluation on `T` -/

/-- The cofactor `hₖ` of `dᵏ(f^c) = f^{c−k} hₖ`, by its recursion. -/
noncomputable def H (f : (ZMod p)[X]) (c : ℕ) : ℕ → (ZMod p)[X]
  | 0 => 1
  | k + 1 => C ((c - k : ℕ) : ZMod p) * derivative f * H f c k + f * derivative (H f c k)

theorem iterate_derivative_pow_eq (f : (ZMod p)[X]) (c : ℕ) :
    ∀ k ≤ c, derivative^[k] (f ^ c) = f ^ (c - k) * H f c k := by
  intro k
  induction k with
  | zero => intro _; simp [H]
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), derivative_mul, derivative_pow, H]
    have e : c - k = (c - (k + 1)) + 1 := by omega
    rw [e, pow_succ]
    simp only [Nat.add_sub_cancel]
    rw [show ((c - (k + 1) + 1 : ℕ) : ZMod p) = ((c - k : ℕ) : ZMod p) by rw [← e]]
    ring

/-- The polynomial `Qₖ(r, s)`: on `T`, `f(x)ᵏ dᵏ(r + s f^c)(x) = Qₖ(r, s)(x)`. -/
noncomputable def Q (f : (ZMod p)[X]) (c k : ℕ) (r s : (ZMod p)[X]) : (ZMod p)[X] :=
  f ^ k * derivative^[k] r +
    ∑ i ∈ Finset.range (k + 1), k.choose i • (f ^ (k - i) * H f c i * derivative^[k - i] s)

theorem iterate_derivative_add' (k : ℕ) (a b : (ZMod p)[X]) :
    derivative^[k] (a + b) = derivative^[k] a + derivative^[k] b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_add, ih]

/-- **The evaluation on `T`.** -/
theorem eval_Q (f : (ZMod p)[X]) (c k : ℕ) (hk : k ≤ c) (r s : (ZMod p)[X]) (x : ZMod p)
    (hx : (f.eval x) ^ c = 1) :
    (Q f c k r s).eval x = (f.eval x) ^ k * (derivative^[k] (r + s * f ^ c)).eval x := by
  rw [iterate_derivative_add', iterate_derivative_mul, Q, eval_add, eval_add, mul_add, eval_finsetSum,
    eval_finsetSum, Finset.mul_sum]
  congr 1
  · rw [eval_mul, eval_pow]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [iterate_derivative_pow_eq f c i (hik.trans hk)]
  simp only [nsmul_eq_mul, eval_mul, eval_pow, eval_natCast]
  have e : (f.eval x) ^ k * (f.eval x) ^ (c - i) = (f.eval x) ^ (k - i) := by
    rw [← pow_add, show k + (c - i) = (k - i) + c by omega, pow_add, hx, mul_one]
  linear_combination (-((k.choose i : ZMod p) * (derivative^[k - i] s).eval x * (H f c i).eval x)) * e

/-- The auxiliary polynomial `P = Σ_{j<J} X^{jp} (r_j + s_j f^c)`. -/
noncomputable def P (f : (ZMod p)[X]) (c J : ℕ) (r s : ℕ → (ZMod p)[X]) : (ZMod p)[X] :=
  ∑ j ∈ Finset.range J, X ^ (j * p) * (r j + s j * f ^ c)

/-- The conditions `Rₖ = Σ_j X^j Qₖ(r_j, s_j)`. -/
noncomputable def R (f : (ZMod p)[X]) (c J k : ℕ) (r s : ℕ → (ZMod p)[X]) : (ZMod p)[X] :=
  ∑ j ∈ Finset.range J, X ^ j * Q f c k (r j) (s j)

theorem pow_mul_p (x : ZMod p) (j : ℕ) : x ^ (j * p) = x ^ j := by
  rw [mul_comm, pow_mul, ZMod.pow_card]

/-- **The conditions on `T`.** At `x ∈ T`, `Rₖ(x) = f(x)ᵏ (dᵏP)(x)`. -/
theorem eval_R (f : (ZMod p)[X]) (c J k : ℕ) (hk : k ≤ c) (r s : ℕ → (ZMod p)[X]) (x : ZMod p)
    (hx : (f.eval x) ^ c = 1) :
    (R f c J k r s).eval x = (f.eval x) ^ k * (derivative^[k] (P f c J r s)).eval x := by
  rw [R, P, iterate_derivative_sum, eval_finsetSum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iterate_derivative_X_pow_mul_p]
  simp only [eval_mul, eval_pow, eval_X]
  rw [pow_mul_p, eval_Q f c k hk _ _ x hx]
  ring

/-- **Vanishing on `T`.** If `Rₖ = 0` for every `k < ℓ`, `ℓ ≤ c`, and `P ≠ 0`, then `P` vanishes to order at least `ℓ`
at every `x ∈ T`. -/
@[gaimua_req "GM-MCL-028"]
theorem vanishing_on_T (f : (ZMod p)[X]) (c J ℓ : ℕ) (hℓc : ℓ ≤ c) (hcp : c < p) (r s : ℕ → (ZMod p)[X])
    (hR : ∀ k < ℓ, R f c J k r s = 0) (hP : P f c J r s ≠ 0) (x : ZMod p) (hx : (f.eval x) ^ c = 1) :
    ℓ ≤ (P f c J r s).rootMultiplicity x := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact Nat.zero_le _
  have hf0 : f.eval x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hx
    exact zero_ne_one hx
  have hroot : ∀ m ≤ ℓ - 1, (derivative^[m] (P f c J r s)).IsRoot x := by
    intro m hm
    have h := eval_R f c J m (by omega) r s x hx
    rw [hR m (by omega), eval_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hf0)
  have hnz : ∀ m ≤ ℓ - 1, m ≠ 0 → ((m : ℕ) : ZMod p) ∈ nonZeroDivisors (ZMod p) := by
    intro m hm hm0
    rw [mem_nonZeroDivisors_iff_ne_zero, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm0) (by omega)
  have := lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hP hroot hnz
  omega

/-! ## The independence of the auxiliary family

`A + B f^c = 0` gives `f A² = f^p B² = f(X^p) B²`. Lifting `X^{jp}` to `Y^j` in `𝔽_p[Y][X]` (outer variable `X`,
coefficients in `𝔽_p[Y]`) is undone by the substitution `Y ↦ X^p`, which is injective on the polynomials of `X`-degree
below `p`; so `f(X) A*² = f(Y) B*²`, and when `f` has a simple root at `0` the orders at `X = 0` are odd on the left and
even on the right. -/

/-- The substitution `Y ↦ X^p` on `𝔽_p[Y][X]`. -/
noncomputable def phi : (ZMod p)[X][X] →+* (ZMod p)[X] :=
  eval₂RingHom (expand (ZMod p) p : (ZMod p)[X] →+* (ZMod p)[X]) X

theorem phi_C (a : (ZMod p)[X]) : phi (C a) = expand (ZMod p) p a := by
  simp [phi]

theorem phi_map_C (q : (ZMod p)[X]) : phi (q.map C) = q := by
  rw [phi, coe_eval₂RingHom, eval₂_map]
  have : (expand (ZMod p) p : (ZMod p)[X] →+* (ZMod p)[X]).comp C = C := RingHom.ext fun a => by simp
  rw [this, eval₂_C_X]

theorem phi_eq (q : (ZMod p)[X][X]) (hq : q.natDegree < p) :
    phi q = ∑ n ∈ Finset.range p, expand (ZMod p) p (q.coeff n) * X ^ n := by
  rw [phi, coe_eval₂RingHom, eval₂_eq_sum_range' _ hq]
  rfl

theorem phi_coeff (q : (ZMod p)[X][X]) (hq : q.natDegree < p) (t i : ℕ) (hi : i < p) :
    (phi q).coeff (t * p + i) = (q.coeff i).coeff t := by
  have hp0 : 0 < p := hp.out.pos
  rw [phi_eq q hq, finsetSum_coeff, Finset.sum_eq_single i]
  · rw [coeff_mul_X_pow', ite_eq_left (by omega), coeff_expand hp0, Nat.add_sub_cancel,
      ite_eq_left (Dvd.intro_left t rfl), Nat.mul_div_cancel _ hp0]
  · intro n hn hni
    have hn' : n < p := Finset.mem_range.mp hn
    rw [coeff_mul_X_pow']
    split_ifs with h1
    · rw [coeff_expand hp0, ite_eq_right]
      rintro ⟨e, he⟩
      have key : n + p * e = i + p * t := by
        rw [mul_comm t p] at he h1
        generalize p * e = u at he ⊢
        generalize p * t = w at he h1 ⊢
        omega
      have hmod := congrArg (· % p) key
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn', Nat.mod_eq_of_lt hi] at hmod
      exact hni hmod
    · rfl
  · intro h
    exact absurd (Finset.mem_range.mpr hi) h

theorem phi_inj (q : (ZMod p)[X][X]) (hq : q.natDegree < p) (h0 : phi q = 0) : q = 0 := by
  ext i t
  simp only [coeff_zero]
  by_cases hi : i < p
  · rw [← phi_coeff q hq t i hi, h0, coeff_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (p := q) (by omega), coeff_zero]

/-- The lift `Σ_j Y^j r_j(X)` of `Σ_j X^{jp} r_j`. -/
noncomputable def liftY (J : ℕ) (r : ℕ → (ZMod p)[X]) : (ZMod p)[X][X] :=
  ∑ j ∈ Finset.range J, C (X ^ j) * (r j).map C

theorem phi_liftY (J : ℕ) (r : ℕ → (ZMod p)[X]) :
    phi (liftY J r) = ∑ j ∈ Finset.range J, X ^ (j * p) * r j := by
  simp only [liftY, map_sum, map_mul, phi_C, phi_map_C, map_pow, expand_X]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul, mul_comm p j]

theorem natDegree_liftY (J n : ℕ) (r : ℕ → (ZMod p)[X]) (hr : ∀ j ∈ Finset.range J, (r j).natDegree ≤ n) :
    (liftY J r).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (hr j hj))

theorem liftY_coeff (J : ℕ) (r : ℕ → (ZMod p)[X]) (j i : ℕ) (hj : j < J) :
    ((liftY J r).coeff i).coeff j = (r j).coeff i := by
  simp only [liftY, finsetSum_coeff, coeff_C_mul, coeff_map]
  rw [Finset.sum_eq_single j]
  · rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_C_zero]
  · intro n _ hn
    rw [coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_C, ite_eq_right (by omega)]
    · rfl
  · intro h
    exact absurd (Finset.mem_range.mpr hj) h

theorem natTrailingDegree_map_C (f : (ZMod p)[X]) :
    (f.map (C : ZMod p →+* (ZMod p)[X])).natTrailingDegree = f.natTrailingDegree := by
  unfold natTrailingDegree trailingDegree
  rw [support_map_of_injective _ C_injective]

/-- **Independence.** If `f` has a simple root at `0` and `2K + m ≤ p + 1`, the polynomials `X^{jp+i}` and
`X^{jp+i} f^c` (`j < J`, `i < K`) are linearly independent: `P = 0` forces every `r_j` and `s_j` to vanish. -/
@[gaimua_req "GM-MCL-028"]
theorem independent (f : (ZMod p)[X]) (hf0 : f.coeff 0 = 0) (hf1 : f.coeff 1 ≠ 0) (c J K m : ℕ)
    (hc : 2 * c + 1 = p) (hm : f.natDegree ≤ m) (hK0 : 0 < K) (hK : 2 * K + m ≤ p + 1)
    (r s : ℕ → (ZMod p)[X]) (hr : ∀ j ∈ Finset.range J, (r j).natDegree < K)
    (hs : ∀ j ∈ Finset.range J, (s j).natDegree < K) (h : P f c J r s = 0) :
    ∀ j < J, r j = 0 ∧ s j = 0 := by
  have hf : f ≠ 0 := fun h0 => hf1 (by rw [h0, coeff_zero])
  set A := ∑ j ∈ Finset.range J, X ^ (j * p) * r j with hAdef
  set B := ∑ j ∈ Finset.range J, X ^ (j * p) * s j with hBdef
  have hP : P f c J r s = A + B * f ^ c := by
    simp only [P, A, B, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  have key : f * A ^ 2 = expand (ZMod p) p f * B ^ 2 := by
    have hA : A = -(B * f ^ c) := eq_neg_of_add_eq_zero_left (hP ▸ h)
    have hpow : f ^ p = f ^ (2 * c + 1) := by rw [hc]
    rw [ZMod.expand_card, hpow, hA]
    ring
  set A' := liftY J r
  set B' := liftY J s
  set q := f.map C * A' ^ 2 - C f * B' ^ 2
  have hq : phi q = 0 := by
    simp only [q, map_sub, map_mul, map_pow, phi_map_C, phi_C, A', B', phi_liftY]
    rw [← hAdef, ← hBdef, key, sub_self]
  have hA' : A'.natDegree ≤ K - 1 := natDegree_liftY J _ r fun j hj => by have := hr j hj; omega
  have hB' : B'.natDegree ≤ K - 1 := natDegree_liftY J _ s fun j hj => by have := hs j hj; omega
  have hdeg : q.natDegree < p := by
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt natDegree_mul_le ?_
      have h1 := (natDegree_map_le (f := (C : ZMod p →+* (ZMod p)[X])) (p := f)).trans hm
      have h2 : (A' ^ 2).natDegree ≤ 2 * (K - 1) := natDegree_pow_le.trans (by omega)
      omega
    · refine lt_of_le_of_lt natDegree_mul_le ?_
      have h2 : (B' ^ 2).natDegree ≤ 2 * (K - 1) := natDegree_pow_le.trans (by omega)
      rw [natDegree_C]
      omega
  have hE : f.map C * A' ^ 2 = C f * B' ^ 2 := sub_eq_zero.mp (phi_inj q hdeg hq)
  have hfm : f.map (C : ZMod p →+* (ZMod p)[X]) ≠ 0 := (Polynomial.map_ne_zero_iff C_injective).mpr hf
  have hCf : (C f : (ZMod p)[X][X]) ≠ 0 := C_ne_zero.mpr hf
  have h0 : A' = 0 ∧ B' = 0 := by
    by_cases hB : B' = 0
    · refine ⟨?_, hB⟩
      rw [hB, zero_pow two_ne_zero, mul_zero] at hE
      exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp hE).resolve_left hfm)
    · exfalso
      have hA : A' ≠ 0 := by
        intro hA
        rw [hA, zero_pow two_ne_zero, mul_zero] at hE
        exact (mul_ne_zero hCf (pow_ne_zero 2 hB)) hE.symm
      have ht := congrArg natTrailingDegree hE
      rw [natTrailingDegree_mul hfm (pow_ne_zero 2 hA), natTrailingDegree_mul hCf (pow_ne_zero 2 hB), sq, sq,
        natTrailingDegree_mul hA hA, natTrailingDegree_mul hB hB, natTrailingDegree_C, natTrailingDegree_map_C] at ht
      have h1 : f.natTrailingDegree = 1 := by
        refine le_antisymm (natTrailingDegree_le_of_ne_zero hf1) (Nat.one_le_iff_ne_zero.mpr fun h0 => hf ?_)
        exact trailingCoeff_eq_zero.mp (by rw [trailingCoeff, h0, hf0])
      omega
  intro j hj
  constructor
  · ext i
    rw [← liftY_coeff J r j i hj, show liftY J r = A' from rfl, h0.1, coeff_zero, coeff_zero, coeff_zero]
  · ext i
    rw [← liftY_coeff J s j i hj, show liftY J s = B' from rfl, h0.2, coeff_zero, coeff_zero, coeff_zero]

/-! ## Degrees -/

theorem natDegree_H (f : (ZMod p)[X]) (c : ℕ) : ∀ k, (H f c k).natDegree ≤ k * (f.natDegree - 1)
  | 0 => by simp [H]
  | k + 1 => by
    have hd := natDegree_H f c k
    rw [H]
    have h1 : (C ((c - k : ℕ) : ZMod p) * derivative f * H f c k).natDegree ≤ (k + 1) * (f.natDegree - 1) := by
      refine (natDegree_mul_le).trans ?_
      refine (Nat.add_le_add_right ((natDegree_mul_le).trans (by
        simpa using natDegree_derivative_le f)) _).trans ?_
      nlinarith [hd]
    have h2 : (f * derivative (H f c k)).natDegree ≤ (k + 1) * (f.natDegree - 1) := by
      by_cases hz : derivative (H f c k) = 0
      · simp [hz]
      · refine (natDegree_mul_le).trans ?_
        have hdh := natDegree_derivative_le (H f c k)
        have hpos : 1 ≤ (H f c k).natDegree := by
          by_contra hc
          have h0 : (H f c k).natDegree = 0 := by omega
          exact hz (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
        have hd1 : 1 ≤ k * (f.natDegree - 1) := hpos.trans hd
        have hM : 1 ≤ f.natDegree := by
          rcases Nat.eq_zero_or_pos (f.natDegree - 1) with h0 | h0
          · rw [h0, mul_zero] at hd1; omega
          · omega
        have e : (k + 1) * (f.natDegree - 1) = k * (f.natDegree - 1) + (f.natDegree - 1) := by ring
        rw [e]
        omega
    exact (natDegree_add_le _ _).trans (max_le h1 h2)

theorem natDegree_Q (f : (ZMod p)[X]) (c k m n : ℕ) (hm : f.natDegree ≤ m) (r s : (ZMod p)[X])
    (hr : r.natDegree ≤ n) (hs : s.natDegree ≤ n) : (Q f c k r s).natDegree ≤ k * m + n := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    have h1 := natDegree_pow_le (p := f) (n := k)
    have h2 := natDegree_iterate_derivative r k
    have h3 : k * f.natDegree ≤ k * m := Nat.mul_le_mul_left _ hm
    omega
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_smul_le _ _).trans ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine natDegree_mul_le.trans ?_
    have h1 := natDegree_mul_le (p := f ^ (k - i)) (q := H f c i)
    have h2 := natDegree_pow_le (p := f) (n := k - i)
    have h3 := natDegree_H f c i
    have h4 := natDegree_iterate_derivative s (k - i)
    have e1 : i * (f.natDegree - 1) ≤ i * f.natDegree := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have e2 : (k - i) * f.natDegree + i * f.natDegree = k * f.natDegree := by
      rw [← add_mul, Nat.sub_add_cancel hik]
    have e3 : k * f.natDegree ≤ k * m := Nat.mul_le_mul_left _ hm
    omega

theorem natDegree_P (f : (ZMod p)[X]) (c J m n : ℕ) (hm : f.natDegree ≤ m) (r s : ℕ → (ZMod p)[X])
    (hr : ∀ j ∈ Finset.range J, (r j).natDegree ≤ n) (hs : ∀ j ∈ Finset.range J, (s j).natDegree ≤ n) :
    (P f c J r s).natDegree ≤ (J - 1) * p + (n + c * m) := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hj' : j ≤ J - 1 := by have := Finset.mem_range.mp hj; omega
  refine natDegree_mul_le.trans ?_
  have h1 := natDegree_X_pow_le (R := ZMod p) (j * p)
  have h2 : (r j + s j * f ^ c).natDegree ≤ n + c * m := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · have := hr j hj; omega
    · refine natDegree_mul_le.trans ?_
      have := hs j hj
      have := natDegree_pow_le (p := f) (n := c)
      have : c * f.natDegree ≤ c * m := Nat.mul_le_mul_left _ hm
      omega
  have h3 : j * p ≤ (J - 1) * p := Nat.mul_le_mul_right _ hj'
  omega

theorem natDegree_R (f : (ZMod p)[X]) (c J k m n : ℕ) (hm : f.natDegree ≤ m) (r s : ℕ → (ZMod p)[X])
    (hr : ∀ j ∈ Finset.range J, (r j).natDegree ≤ n) (hs : ∀ j ∈ Finset.range J, (s j).natDegree ≤ n) :
    (R f c J k r s).natDegree ≤ J + (k * m + n) := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => natDegree_mul_le.trans ?_
  have := natDegree_X_pow_le (R := ZMod p) j
  have := natDegree_Q f c k m n hm (r j) (s j) (hr j hj) (hs j hj)
  have := Finset.mem_range.mp hj
  omega

/-! ## Linearity -/

theorem Q_add (f : (ZMod p)[X]) (c k : ℕ) (r r' s s' : (ZMod p)[X]) :
    Q f c k (r + r') (s + s') = Q f c k r s + Q f c k r' s' := by
  simp only [Q, iterate_derivative_add', mul_add, smul_add, Finset.sum_add_distrib]
  abel

theorem Q_C_mul (f : (ZMod p)[X]) (c k : ℕ) (a : ZMod p) (r s : (ZMod p)[X]) :
    Q f c k (C a * r) (C a * s) = C a * Q f c k r s := by
  simp only [Q, iterate_derivative_C_mul, mul_add, Finset.mul_sum, nsmul_eq_mul]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem P_add (f : (ZMod p)[X]) (c J : ℕ) (r r' s s' : ℕ → (ZMod p)[X]) :
    P f c J (fun j => r j + r' j) (fun j => s j + s' j) = P f c J r s + P f c J r' s' := by
  simp only [P, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem P_C_mul (f : (ZMod p)[X]) (c J : ℕ) (a : ZMod p) (r s : ℕ → (ZMod p)[X]) :
    P f c J (fun j => C a * r j) (fun j => C a * s j) = C a * P f c J r s := by
  simp only [P, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem R_add (f : (ZMod p)[X]) (c J k : ℕ) (r r' s s' : ℕ → (ZMod p)[X]) :
    R f c J k (fun j => r j + r' j) (fun j => s j + s' j) = R f c J k r s + R f c J k r' s' := by
  simp only [R, Q_add, mul_add, Finset.sum_add_distrib]

theorem R_C_mul (f : (ZMod p)[X]) (c J k : ℕ) (a : ZMod p) (r s : ℕ → (ZMod p)[X]) :
    R f c J k (fun j => C a * r j) (fun j => C a * s j) = C a * R f c J k r s := by
  simp only [R, Q_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The coefficients `a ↦ Σ_{i<K} aᵢ Xⁱ`. -/
noncomputable def poly (K : ℕ) : (Fin K → ZMod p) →ₗ[ZMod p] (ZMod p)[X] :=
  ∑ i : Fin K, (LinearMap.proj i).smulRight (X ^ (i : ℕ))

theorem poly_apply (K : ℕ) (a : Fin K → ZMod p) : poly K a = ∑ i : Fin K, a i • X ^ (i : ℕ) := by
  simp [poly]

theorem poly_coeff (K : ℕ) (a : Fin K → ZMod p) (i : Fin K) : (poly K a).coeff i = a i := by
  simp [poly_apply, finsetSum_coeff, coeff_smul, coeff_X_pow, Fin.val_inj]

theorem natDegree_poly (K : ℕ) (hK : 0 < K) (a : Fin K → ZMod p) : (poly K a).natDegree ≤ K - 1 := by
  rw [poly_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_smul_le _ _).trans
    ((natDegree_X_pow_le _).trans (by have := i.isLt; omega))

/-- The coefficient space of the candidates: `(r_j, s_j)_{j<J}`, each of degree below `K`. -/
abbrev Coef (p J K : ℕ) := Fin J → (Fin K → ZMod p) × (Fin K → ZMod p)

noncomputable def rr {J K : ℕ} (v : Coef p J K) (j : ℕ) : (ZMod p)[X] :=
  if h : j < J then poly K (v ⟨j, h⟩).1 else 0

noncomputable def ss {J K : ℕ} (v : Coef p J K) (j : ℕ) : (ZMod p)[X] :=
  if h : j < J then poly K (v ⟨j, h⟩).2 else 0

theorem rr_add {J K : ℕ} (v w : Coef p J K) (j : ℕ) : rr (v + w) j = rr v j + rr w j := by
  unfold rr; split_ifs <;> simp [map_add]

theorem ss_add {J K : ℕ} (v w : Coef p J K) (j : ℕ) : ss (v + w) j = ss v j + ss w j := by
  unfold ss; split_ifs <;> simp [map_add]

theorem rr_smul {J K : ℕ} (a : ZMod p) (v : Coef p J K) (j : ℕ) : rr (a • v) j = C a * rr v j := by
  unfold rr; split_ifs <;> simp [map_smul, smul_eq_C_mul]

theorem ss_smul {J K : ℕ} (a : ZMod p) (v : Coef p J K) (j : ℕ) : ss (a • v) j = C a * ss v j := by
  unfold ss; split_ifs <;> simp [map_smul, smul_eq_C_mul]

theorem rr_fin {J K : ℕ} (v : Coef p J K) (j : Fin J) : rr v j = poly K (v j).1 := by
  simp [rr]

theorem ss_fin {J K : ℕ} (v : Coef p J K) (j : Fin J) : ss v j = poly K (v j).2 := by
  simp [ss]

theorem natDegree_rr {J K : ℕ} (hK : 0 < K) (v : Coef p J K) (j : ℕ) : (rr v j).natDegree ≤ K - 1 := by
  unfold rr; split_ifs
  · exact natDegree_poly K hK _
  · simp

theorem natDegree_ss {J K : ℕ} (hK : 0 < K) (v : Coef p J K) (j : ℕ) : (ss v j).natDegree ≤ K - 1 := by
  unfold ss; split_ifs
  · exact natDegree_poly K hK _
  · simp

/-- The candidate map `v ↦ P`. -/
noncomputable def candidates (f : (ZMod p)[X]) (c J K : ℕ) : Coef p J K →ₗ[ZMod p] (ZMod p)[X] where
  toFun v := P f c J (rr v) (ss v)
  map_add' v w := by
    rw [show rr (v + w) = fun j => rr v j + rr w j from funext (rr_add v w),
      show ss (v + w) = fun j => ss v j + ss w j from funext (ss_add v w)]
    exact P_add f c J (rr v) (rr w) (ss v) (ss w)
  map_smul' a v := by
    rw [show rr (a • v) = fun j => C a * rr v j from funext (rr_smul a v),
      show ss (a • v) = fun j => C a * ss v j from funext (ss_smul a v), RingHom.id_apply, smul_eq_C_mul]
    exact P_C_mul f c J a (rr v) (ss v)

/-- The conditions map `v ↦ (the coefficients below N of R_k)_{k<ℓ}`. -/
noncomputable def conditions (f : (ZMod p)[X]) (c J K ℓ N : ℕ) : Coef p J K →ₗ[ZMod p] (Fin ℓ → Fin N → ZMod p) where
  toFun v := fun k n => (R f c J k (rr v) (ss v)).coeff n
  map_add' v w := by
    funext k n
    rw [show rr (v + w) = fun j => rr v j + rr w j from funext (rr_add v w),
      show ss (v + w) = fun j => ss v j + ss w j from funext (ss_add v w), R_add]
    simp only [coeff_add, Pi.add_apply]
  map_smul' a v := by
    funext k n
    rw [show rr (a • v) = fun j => C a * rr v j from funext (rr_smul a v),
      show ss (a • v) = fun j => C a * ss v j from funext (ss_smul a v), R_C_mul]
    simp only [coeff_C_mul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]

/-! ## The point-count inequality -/

/-- **Stepanov's point-count inequality.** Let `p = 2c + 1` be an odd prime, `f ∈ 𝔽_p[X]` of degree at most `m` with
a simple root at `0`, and `T = {x : f(x)^c = 1}`. For `K ≥ 1` with `2K + m ≤ p + 1`, `ℓ ≤ c`, and `J` with
`ℓ (J + K + ℓ m) < 2 J K`, `ℓ |T| ≤ (J − 1) p + (K − 1) + c m`. -/
@[gaimua_req "GM-MCL-028"]
theorem point_count (f : (ZMod p)[X]) (hf0 : f.coeff 0 = 0) (hf1 : f.coeff 1 ≠ 0) (c J K ℓ m : ℕ)
    (hc : 2 * c + 1 = p) (hm : f.natDegree ≤ m) (hK0 : 0 < K) (hK : 2 * K + m ≤ p + 1) (hℓ : ℓ ≤ c)
    (hdim : ℓ * (J + K + ℓ * m) < J * (K + K)) :
    ℓ * (Finset.univ.filter fun x : ZMod p => (f.eval x) ^ c = 1).card ≤ (J - 1) * p + (K - 1 + c * m) := by
  refine stepanov_count' (candidates f c J K) _
    (fun v => natDegree_P f c J m (K - 1) hm (rr v) (ss v) (fun j _ => natDegree_rr hK0 v j)
      (fun j _ => natDegree_ss hK0 v j))
    (conditions f c J K ℓ (J + K + ℓ * m)) _ ℓ ?_ ?_
  · intro v hv hz x hx
    have hR : ∀ k < ℓ, R f c J k (rr v) (ss v) = 0 := by
      intro k hk
      ext n
      rw [coeff_zero]
      by_cases hn : n < J + K + ℓ * m
      · exact congrFun (congrFun hz ⟨k, hk⟩) ⟨n, hn⟩
      · refine coeff_eq_zero_of_natDegree_lt ?_
        have h1 := natDegree_R f c J k m (K - 1) hm (rr v) (ss v) (fun j _ => natDegree_rr hK0 v j)
          (fun j _ => natDegree_ss hK0 v j)
        have h2 : k * m ≤ ℓ * m := Nat.mul_le_mul_right _ hk.le
        omega
    have hP : P f c J (rr v) (ss v) ≠ 0 := by
      intro h0
      apply hv
      have hi := independent f hf0 hf1 c J K m hc hm hK0 hK (rr v) (ss v)
        (fun j _ => by have := natDegree_rr hK0 v j; omega) (fun j _ => by have := natDegree_ss hK0 v j; omega) h0
      funext j
      have h1 := (hi j j.isLt).1
      have h2 := (hi j j.isLt).2
      rw [rr_fin] at h1
      rw [ss_fin] at h2
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · rw [← poly_coeff K (v j).1 i, h1, coeff_zero]; rfl
      · rw [← poly_coeff K (v j).2 i, h2, coeff_zero]; rfl
    exact vanishing_on_T f c J ℓ hℓ (by omega) (rr v) (ss v) hR hP x (Finset.mem_filter.mp hx).2
  · simp only [Module.finrank_pi_fintype, Module.finrank_prod, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    exact hdim

/-! ## An instance: cubics over `𝔽_{1000003}` -/

instance fact_prime_1000003 : Fact (Nat.Prime 1000003) := ⟨by norm_num⟩

/-- **The bound at `p = 1000003`, `deg f ≤ 3`** (`ℓ = 534`, `J = 268`, `K = 500000`): at most `503746` of the
`x ∈ 𝔽_p` have `f(x)` a nonzero square, against `(p − 1)/2 = 500001` for `f = X` — so the affine curve
`y² = f(x)` has at most `2 · 503746 + 3 = p + 7492` points, an upper bound of the shape `p + O(√p)`
(`7492 < 7.5 √p`). -/
@[gaimua_req "GM-MCL-028"]
theorem point_count_cubic (f : (ZMod 1000003)[X]) (hm : f.natDegree ≤ 3) (hf0 : f.coeff 0 = 0)
    (hf1 : f.coeff 1 ≠ 0) :
    (Finset.univ.filter fun x : ZMod 1000003 => (f.eval x) ^ 500001 = 1).card ≤ 503746 := by
  have h := point_count f hf0 hf1 500001 268 500000 534 3 (by norm_num) hm (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  omega

end GaiMua.Campaigns.K4StCount
