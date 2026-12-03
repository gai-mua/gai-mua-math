module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.BigOperators.Ring.Multiset
public import GaiMua.Req
public import GaiMua.Core.Method.Library

/-!
# The effective module and tensor amplification (M4.5-2; HS-01, HS-02 of the sign-only proof)

The sign of the sign-only proof of Deligne's bound (Alpöge's footnote 3, written out in Hexagon 2611.00789) is a
positive multiplicity. A power sum `Σ cⱼ λⱼⁿ` with distinct `λⱼ` and nonzero coefficients cannot be small unless every
`λⱼ` is small; if the coefficients are positive, coincident terms cannot cancel either. The trace of the powers of an
endomorphism is such a sum, with the eigenvalues counted with their algebraic multiplicities (a multiset), and the
trace of a tensor power is the power of the trace.

* `effective_power_sum` (HS-01): `λ` injective, every `cⱼ ≠ 0`, `‖Σ cⱼ λⱼⁿ‖ ≤ C·Bⁿ` for every `n ≥ 1`, `0 ≤ B` ⇒ every
  `‖λⱼ‖ ≤ B`. The proof is algebraic: the polynomial vanishing at the other dominant `λₖ` isolates one of them, and the
  dominant terms would grow faster than the bound.
* `multiset_power_sum`: the same for a multiset of eigenvalues (positive multiplicities), `tr s n = Σ_{μ∈s} μⁿ`.
* `tpow`, `tr_tpow`, `mem_tpow`: the multiset of a `k`-fold tensor power; its trace is the `k`-th power of the trace,
  and `αᵏ` belongs to it when `α` belongs to the factor.
* `amplify` (HS-02): if for unboundedly many `k` some effective module containing `αᵏ` has trace bounded by
  `C_k·(q^(k a + c_k))ⁿ`, and `c_k / k → 0`, then `‖α‖ ≤ qᵃ`.
* `sign_only_amplify`: the form the proof uses — a remainder `R_{k,n}` with `ε_k R_{k,n} = tr(V)ⁿᵏ + tr(K_k)ⁿ` (the
  `k`-th tensor power of `V` plus an actual kernel), bounded as above, bounds every eigenvalue of `V`.

The multiset is the interface to cohomology: for an endomorphism of a finite-dimensional complex space it is the
multiset of roots of the characteristic polynomial, whose power sums are the traces of the powers (classical; the
link is a declared input of the sign-only formalism, not proved here).
-/

@[expose] public section

namespace GaiMua.Method.EffectiveModule

open Polynomial Finset Filter Topology

/-! ## HS-01 -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The polynomial vanishing at every `λ' k`, `k ∈ s`, except at `j`. -/
noncomputable def ann (lam : ι → ℂ) (s : Finset ι) (j : ι) : ℂ[X] := ∏ k ∈ s.erase j, (X - C (lam k))

omit [Fintype ι] in
theorem eval_ann_self (lam : ι → ℂ) (hinj : Function.Injective lam) (s : Finset ι) (j : ι) :
    (ann lam s j).eval (lam j) ≠ 0 := by
  simp only [ann, eval_prod, eval_sub, eval_X, eval_C]
  rw [prod_ne_zero_iff]
  intro k hk
  exact sub_ne_zero.mpr fun h => (mem_erase.mp hk).1 (hinj h).symm

omit [Fintype ι] in
theorem eval_ann_other (lam : ι → ℂ) (s : Finset ι) (j k : ι) (hk : k ∈ s) (hkj : k ≠ j) :
    (ann lam s j).eval (lam k) = 0 := by
  simp only [ann, eval_prod, eval_sub, eval_X, eval_C]
  exact prod_eq_zero (mem_erase.mpr ⟨hkj, hk⟩) (sub_self _)

omit [DecidableEq ι] in
/-- Shifting a power sum by the coefficients of a polynomial evaluates the polynomial at each base. -/
theorem shift (c lam : ι → ℂ) (Q : ℂ[X]) (n : ℕ) :
    ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * ∑ k, c k * lam k ^ (n + i) =
      ∑ k, c k * lam k ^ n * Q.eval (lam k) := by
  simp_rw [eval_eq_sum_range, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

/-- **HS-01: effective power sums.** -/
@[gaimua_req "GM-TGD-006"]
theorem effective_power_sum (c lam : ι → ℂ) (hinj : Function.Injective lam) (hc : ∀ j, c j ≠ 0) (C B : ℝ)
    (hB : 0 ≤ B) (hS : ∀ n : ℕ, 1 ≤ n → ‖∑ k, c k * lam k ^ n‖ ≤ C * B ^ n) (j : ι) : ‖lam j‖ ≤ B := by
  by_contra hj
  push Not at hj
  obtain ⟨j0, -, hj0⟩ := exists_max_image univ (fun k => ‖lam k‖) ⟨j, mem_univ _⟩
  set M := ‖lam j0‖ with hMdef
  have hBM : B < M := lt_of_lt_of_le hj (hj0 j (mem_univ _))
  have hM0 : 0 < M := lt_of_le_of_lt hB hBM
  set J := univ.filter fun k => ‖lam k‖ = M
  set O := univ.filter fun k => ¬ ‖lam k‖ = M
  have hj0J : j0 ∈ J := mem_filter.mpr ⟨mem_univ _, rfl⟩
  -- the radius of everything that is not dominant
  set r := (insert B (O.image fun k => ‖lam k‖)).max' (insert_nonempty _ _)
  have hBr : B ≤ r := le_max' _ _ (mem_insert_self _ _)
  have hOr : ∀ k ∈ O, ‖lam k‖ ≤ r := fun k hk =>
    le_max' _ _ (mem_insert_of_mem (mem_image_of_mem (fun k => ‖lam k‖) hk))
  have hrM : r < M := by
    refine (max'_lt_iff _ _).mpr fun y hy => ?_
    rcases mem_insert.mp hy with rfl | hy
    · exact hBM
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
      exact lt_of_le_of_ne (hj0 k (mem_univ _)) (mem_filter.mp hk).2
  have hr0 : 0 ≤ r := hB.trans hBr
  set Q := ann lam J j0
  set a := ‖c j0‖ * ‖Q.eval (lam j0)‖
  have ha : 0 < a := mul_pos (norm_pos_iff.mpr (hc j0)) (norm_pos_iff.mpr (eval_ann_self lam hinj J j0))
  set K1 := ∑ i ∈ range (Q.natDegree + 1), ‖Q.coeff i‖ * (|C| * B ^ i)
  set K2 := ∑ k ∈ O, ‖c k‖ * ‖Q.eval (lam k)‖
  -- the isolated dominant term
  have key : ∀ n, c j0 * lam j0 ^ n * Q.eval (lam j0) =
      (∑ i ∈ range (Q.natDegree + 1), Q.coeff i * ∑ k, c k * lam k ^ (n + i)) -
        ∑ k ∈ O, c k * lam k ^ n * Q.eval (lam k) := by
    intro n
    rw [shift, ← sum_filter_add_sum_filter_not univ (fun k => ‖lam k‖ = M), ← add_sum_erase J _ hj0J]
    have h0 : ∑ k ∈ J.erase j0, c k * lam k ^ n * Q.eval (lam k) = 0 :=
      sum_eq_zero fun k hk => by
        rw [eval_ann_other lam J j0 k (mem_of_mem_erase hk) (ne_of_mem_erase hk), mul_zero]
    rw [h0, add_zero]
    ring
  have bound : ∀ n, 1 ≤ n → a * M ^ n ≤ (K1 + K2) * r ^ n := by
    intro n hn1
    have e1 : ‖∑ i ∈ range (Q.natDegree + 1), Q.coeff i * ∑ k, c k * lam k ^ (n + i)‖ ≤ K1 * r ^ n := by
      refine (norm_sum_le _ _).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul]
      have h1 := hS (n + i) (by omega)
      have h2 : C * B ^ (n + i) ≤ |C| * B ^ i * r ^ n := by
        rw [pow_add]
        have hBn : B ^ n ≤ r ^ n := pow_le_pow_left₀ hB hBr n
        have hBi : 0 ≤ B ^ i := pow_nonneg hB i
        calc C * (B ^ n * B ^ i) ≤ |C| * (B ^ n * B ^ i) :=
              mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg (pow_nonneg hB n) hBi)
          _ ≤ |C| * (r ^ n * B ^ i) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBn hBi) (abs_nonneg C)
          _ = |C| * B ^ i * r ^ n := by ring
      calc ‖Q.coeff i‖ * ‖∑ k, c k * lam k ^ (n + i)‖ ≤ ‖Q.coeff i‖ * (|C| * B ^ i * r ^ n) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)
        _ = ‖Q.coeff i‖ * (|C| * B ^ i) * r ^ n := by ring
    have e2 : ‖∑ k ∈ O, c k * lam k ^ n * Q.eval (lam k)‖ ≤ K2 * r ^ n := by
      refine (norm_sum_le _ _).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun k hk => ?_
      rw [norm_mul, norm_mul, norm_pow]
      have := pow_le_pow_left₀ (norm_nonneg _) (hOr k hk) n
      nlinarith [norm_nonneg (c k), norm_nonneg (Q.eval (lam k)), mul_nonneg (norm_nonneg (c k))
        (norm_nonneg (Q.eval (lam k)))]
    have e0 : ‖c j0 * lam j0 ^ n * Q.eval (lam j0)‖ = a * M ^ n := by
      rw [norm_mul, norm_mul, norm_pow]
      ring
    rw [← e0, key n]
    exact (norm_sub_le _ _).trans (by linarith)
  -- (r / M)ⁿ → 0 contradicts a ≤ (K1 + K2)·(r / M)ⁿ
  have ht : Tendsto (fun n : ℕ => (K1 + K2) * (r / M) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr0 hM0.le)
      ((div_lt_one hM0).mpr hrM)).const_mul (K1 + K2)
  obtain ⟨n, hn, hn1⟩ := ((ht.eventually (gt_mem_nhds ha)).and (eventually_ge_atTop 1)).exists
  have hb := bound n hn1
  have hMn : 0 < M ^ n := pow_pos hM0 n
  have : a ≤ (K1 + K2) * (r / M) ^ n := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ hMn]
    exact hb
  linarith

/-! ## Multisets of eigenvalues -/

/-- The trace of the `n`-th power of an effective module given by its multiset of eigenvalues. -/
def tr (s : Multiset ℂ) (n : ℕ) : ℂ := (s.map (· ^ n)).sum

/-- **HS-01 with positive multiplicities.** Coincident eigenvalues are counted, never cancelled. -/
@[gaimua_req "GM-TGD-006"]
theorem multiset_power_sum (s : Multiset ℂ) (C B : ℝ) (hB : 0 ≤ B) (hS : ∀ n : ℕ, 1 ≤ n → ‖tr s n‖ ≤ C * B ^ n) :
    ∀ μ ∈ s, ‖μ‖ ≤ B := by
  classical
  intro μ hμ
  let ι := {x // x ∈ s.toFinset}
  have h := effective_power_sum (ι := ι) (fun x => (s.count x.1 : ℂ)) (fun x => x.1) Subtype.val_injective
    (fun x => Nat.cast_ne_zero.mpr (Multiset.count_ne_zero.mpr (Multiset.mem_toFinset.mp x.2))) C B hB
    (fun n hn => by
      have e : tr s n = ∑ x : ι, (s.count x.1 : ℂ) * x.1 ^ n := by
        rw [tr, Finset.sum_multiset_map_count, ← Finset.sum_coe_sort s.toFinset]
        exact Finset.sum_congr rfl fun x _ => by rw [nsmul_eq_mul]
      rw [← e]
      exact hS n hn) ⟨μ, Multiset.mem_toFinset.mpr hμ⟩
  exact h

/-- The multiset of eigenvalues of a `k`-fold tensor power. -/
def tpow (s : Multiset ℂ) : ℕ → Multiset ℂ
  | 0 => {1}
  | k + 1 => s.bind fun a => (tpow s k).map (a * ·)

theorem tr_tpow (s : Multiset ℂ) (n : ℕ) : ∀ k, tr (tpow s k) n = tr s n ^ k
  | 0 => by simp [tpow, tr]
  | k + 1 => by
    have ih := tr_tpow s n k
    simp only [tr] at ih ⊢
    rw [tpow, Multiset.map_bind, Multiset.sum_bind]
    simp only [Multiset.map_map, Function.comp_def, mul_pow]
    simp only [Multiset.sum_map_mul_left, ih]
    rw [Multiset.sum_map_mul_right, pow_succ']

theorem mem_tpow (s : Multiset ℂ) (α : ℂ) (hα : α ∈ s) : ∀ k, α ^ k ∈ tpow s k
  | 0 => by simp [tpow]
  | k + 1 => by
    simp only [tpow, Multiset.mem_bind, Multiset.mem_map]
    exact ⟨α, hα, α ^ k, mem_tpow s α hα k, by ring⟩

/-! ## HS-02 -/

/-- **HS-02: tensor amplification.** -/
@[gaimua_req "GM-TGD-006"]
theorem amplify (α : ℂ) (q a : ℝ) (hq : 1 ≤ q) (cst : ℕ → ℝ) (C : ℕ → ℝ) (W : ℕ → Multiset ℂ)
    (hcst : Tendsto (fun k : ℕ => cst k / k) atTop (𝓝 0))
    (hfreq : ∀ N, ∃ k ≥ N, 1 ≤ k ∧ α ^ k ∈ W k ∧ ∀ n, 1 ≤ n → ‖tr (W k) n‖ ≤ C k * (q ^ ((k : ℝ) * a + cst k)) ^ n) :
    ‖α‖ ≤ q ^ a := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have step : ∀ k, 1 ≤ k → α ^ k ∈ W k → (∀ n, 1 ≤ n → ‖tr (W k) n‖ ≤ C k * (q ^ ((k : ℝ) * a + cst k)) ^ n) →
      ‖α‖ ≤ q ^ (a + cst k / k) := by
    intro k hk hmem hb
    have h := multiset_power_sum (W k) (C k) _ (Real.rpow_nonneg hq0.le _) hb (α ^ k) hmem
    rw [norm_pow] at h
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have e : q ^ ((k : ℝ) * a + cst k) = (q ^ (a + cst k / k)) ^ (k : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
      congr 1
      field_simp
    rw [e] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.rpow_nonneg hq0.le _) (by omega)).mp h
  -- ‖α‖ ≤ q^(a + ε_k) along a sequence with ε_k → 0
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  have hcont : Tendsto (fun t : ℝ => q ^ (a + t)) (𝓝 0) (𝓝 (q ^ a)) := by
    have hc : Continuous fun t : ℝ => q ^ (a + t) :=
      (Real.continuous_const_rpow hq0.ne').comp (continuous_const.add continuous_id)
    simpa using hc.tendsto 0
  have hev : ∀ᶠ k : ℕ in atTop, q ^ (a + cst k / k) < q ^ a + δ :=
    (hcont.comp hcst).eventually (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨k, hkN, hk1, hmem, hb⟩ := hfreq N
  exact lt_of_le_of_lt (step k hk1 hmem hb) (hN k hkN)

/-- **The form the sign-only proof uses.** If for unboundedly many `k` a remainder satisfies
`ε_k R_{k,n} = tr(V)ⁿ ᵏ + tr(K_k)ⁿ` (the trace on `V^{⊗k} ⊕ K_k`, `K_k` an actual module) and
`|R_{k,n}| ≤ C_k·(q^(k a + c_k))ⁿ` for `n ≥ 1`, with `c_k / k → 0`, every eigenvalue of `V` has absolute value at most `qᵃ`. -/
@[gaimua_req "GM-TGD-006"]
theorem sign_only_amplify (V : Multiset ℂ) (Kk : ℕ → Multiset ℂ) (R : ℕ → ℕ → ℂ) (ε : ℕ → ℂ)
    (q a : ℝ) (hq : 1 ≤ q) (cst C : ℕ → ℝ)
    (hcst : Tendsto (fun k : ℕ => cst k / k) atTop (𝓝 0))
    (hfreq : ∀ N, ∃ k ≥ N, 1 ≤ k ∧ ‖ε k‖ = 1 ∧ (∀ n, ε k * R k n = tr V n ^ k + tr (Kk k) n) ∧
      ∀ n, 1 ≤ n → ‖R k n‖ ≤ C k * (q ^ ((k : ℝ) * a + cst k)) ^ n) :
    ∀ α ∈ V, ‖α‖ ≤ q ^ a := by
  intro α hα
  refine amplify α q a hq cst C (fun k => tpow V k + Kk k) hcst fun N => ?_
  obtain ⟨k, hkN, hk1, hε, hid, hb⟩ := hfreq N
  refine ⟨k, hkN, hk1, Multiset.mem_add.mpr (Or.inl (mem_tpow V α hα k)), fun n hn => ?_⟩
  have e : tr (tpow V k + Kk k) n = ε k * R k n := by
    rw [hid n, tr, Multiset.map_add, Multiset.sum_add, ← tr, ← tr, tr_tpow]
  rw [e, norm_mul, hε, one_mul]
  exact hb n hn

/-! ## A nonempty instance (G-NONVACUOUS) -/

/-- **The hypotheses of `sign_only_amplify` are satisfiable with `V ≠ 0`:** `V = {q}` (one eigenvalue of weight two,
`a = 1`), `K_k = 0`, `ε = 1`, `R_{k,n} = qⁿᵏ`, `c_k = 0`. -/
theorem sign_only_nonvacuous (q : ℝ) (hq : 1 ≤ q) :
    ∀ α ∈ ({(q : ℂ)} : Multiset ℂ), ‖α‖ ≤ q ^ (1 : ℝ) := by
  refine sign_only_amplify {(q : ℂ)} (fun _ => 0) (fun k n => ((q : ℂ) ^ n) ^ k) (fun _ => 1)
    q 1 hq (fun _ => 0) (fun _ => 1) (by simp) fun N => ⟨N + 1, by omega, by omega, by simp, ?_, ?_⟩
  · intro n
    simp [tr]
  · intro n _
    have hq0 : 0 ≤ q := by linarith
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0, add_zero, mul_one, one_mul,
      Real.rpow_natCast, ← pow_mul, ← pow_mul, mul_comm]

/-! ## The skeleton `amplify.effective-module` (M4.5-4) -/

/-- An instance: the module, the kernels, the remainders and signs, and the exponents. -/
structure Inst where
  V : Multiset ℂ
  K : ℕ → Multiset ℂ
  R : ℕ → ℕ → ℂ
  ε : ℕ → ℂ
  q : ℝ
  a : ℝ
  cst : ℕ → ℝ
  C : ℕ → ℝ

/-- Role 0: the remainder is the trace of an actual module `V^{⊗k} ⊕ K_k`, up to a sign. -/
def c0 (i : Inst) : Prop := ∀ k, 1 ≤ k → ‖i.ε k‖ = 1 ∧ ∀ n, i.ε k * i.R k n = tr i.V n ^ k + tr (i.K k) n
/-- Role 1: the remainder is bounded. -/
def c1 (i : Inst) : Prop :=
  ∀ k, 1 ≤ k → ∀ n, 1 ≤ n → ‖i.R k n‖ ≤ i.C k * (i.q ^ ((k : ℝ) * i.a + i.cst k)) ^ n
/-- Role 2: the loss is sublinear in `k`. -/
def c2 (i : Inst) : Prop := 1 ≤ i.q ∧ Tendsto (fun k : ℕ => i.cst k / k) atTop (𝓝 0)

/-- The effective-module skeleton. -/
noncomputable def skeleton : Skeleton Inst where
  decl := Library.effectiveModule
  certs i := [c0 i, c1 i, c2 i]
  certs_length _ := rfl
  concl i := ∀ α ∈ i.V, ‖α‖ ≤ i.q ^ i.a
  sound i h := by
    obtain ⟨h0, h1, hq, hc⟩ := certified3.1 h
    exact sign_only_amplify i.V i.K i.R i.ε i.q i.a hq i.cst i.C hc fun N =>
      ⟨N + 1, by omega, by omega, (h0 (N + 1) (by omega)).1, (h0 (N + 1) (by omega)).2, h1 (N + 1) (by omega)⟩

/-- **Soundness of the effective-module skeleton.** -/
@[gaimua_req "GM-MCL-001"]
theorem sound (i : Inst) (h : skeleton.Certified i) : ∀ α ∈ i.V, ‖α‖ ≤ i.q ^ i.a := skeleton.apply i h

theorem tr_single (z : ℂ) (n : ℕ) : tr {z} n = z ^ n := by simp [tr]

theorem tr_empty (n : ℕ) : tr 0 n = 0 := by simp [tr]

theorem four_not_le_one : ¬ ‖(4 : ℂ)‖ ≤ (1 : ℝ) := by norm_num

/-- **Every role of the effective-module skeleton is necessary.** Without the module identity, `V = {4}`, `R = 0`; without
the bound, `R_{k,n} = 4ⁿᵏ` over `q = 1`; without the sublinear loss, `c_k = k` over `q = 4`. -/
@[gaimua_req "GM-MCL-007"]
theorem all_necessary : AllNecessary skeleton := by
  intro r
  match r with
  | ⟨0, _⟩ =>
    refine ⟨⟨{4}, fun _ => 0, fun _ _ => 0, fun _ => 1, 1, 0, fun _ => 0, fun _ => 1⟩, fun r' hr => ?_, ?_⟩
    · match r' with
      | ⟨0, _⟩ => exact absurd rfl hr
      | ⟨1, _⟩ => exact show c1 _ from fun k _ n _ => by simp
      | ⟨2, _⟩ => exact show c2 _ from ⟨le_rfl, by simp⟩
    · intro h
      have := h 4 (by simp)
      simp at this
  | ⟨1, _⟩ =>
    refine ⟨⟨{4}, fun _ => 0, fun k n => ((4 : ℂ) ^ n) ^ k, fun _ => 1, 1, 0, fun _ => 0, fun _ => 1⟩,
      fun r' hr => ?_, ?_⟩
    · match r' with
      | ⟨0, _⟩ => exact show c0 _ from fun k _ => ⟨by simp, fun n => by simp [tr_single, tr_empty]⟩
      | ⟨1, _⟩ => exact absurd rfl hr
      | ⟨2, _⟩ => exact show c2 _ from ⟨le_rfl, by simp⟩
    · intro h
      have := h 4 (by simp)
      simp at this
  | ⟨2, _⟩ =>
    refine ⟨⟨{4}, fun _ => 0, fun k n => ((4 : ℂ) ^ n) ^ k, fun _ => 1, 4, 0, fun k => k, fun _ => 1⟩,
      fun r' hr => ?_, ?_⟩
    · match r' with
      | ⟨0, _⟩ => exact show c0 _ from fun k _ => ⟨by simp, fun n => by simp [tr_single, tr_empty]⟩
      | ⟨1, _⟩ =>
        refine show c1 _ from fun k _ n _ => le_of_eq ?_
        simp only [mul_zero, zero_add, one_mul, norm_pow, Complex.norm_ofNat, Real.rpow_natCast]
        rw [← pow_mul, ← pow_mul, mul_comm]
      | ⟨2, _⟩ => exact absurd rfl hr
    · intro h
      have := h 4 (by simp)
      simp at this

end GaiMua.Method.EffectiveModule
