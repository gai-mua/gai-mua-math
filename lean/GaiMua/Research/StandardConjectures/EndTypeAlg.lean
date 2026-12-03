import GaiMua.Research.StandardConjectures.JoinPurity
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The End-type world, fully formalized (M5, P5.6)

This file replaces the analysis edge `frob-gram-analysis` (status C) by a theorem. Its hypotheses are exactly the
published inputs.

**The model.**
* `T = K^r` is the transcendental part of `H²(S̄, ℚ_ℓ(1))` of a surface `S` over `F_q`, with `K = ℚ_ℓ` (any field of
  characteristic `0`). `Q` is the cup product, symmetric and invertible, and `π` is the Frobenius, an isometry.
* Under Künneth and Poincaré duality, `T ⊗ T` is `End(T)`, with the cup product `B φ ψ = tr(φ · Q⁻¹ψᵀQ)`. The algebraic
  classes of `T ⊗ T` form a set `Z ⊂ End(T)`. Its elements are defined over some `F_{q^n}`, so they commute with
  `π^n`; the graphs of the powers of Frobenius lie in `Z`; and intersection numbers of cycles are rational.
* The traces `tr π^k` are rational (Grothendieck–Lefschetz) and equal to the power sums of complex numbers of
  absolute value `1` (Deligne's purity).
* Genericity: `π^n` is cyclic, and the `λ_j^n` are distinct.

**The theorem** `endtype_alg_pos`: every nonzero algebraic class has positive square.

* `commutant_cyclic` — the commutant of a cyclic matrix is its polynomial algebra.
* `toeplitz_definite` — the Toeplitz form of the power sums is positive definite on rational vectors (purity and a
  Vandermonde determinant).
* `endtype_alg_pos` — the theorem.
-/

namespace GaiMua.Research.StandardConjectures.EndTypeAlg

open Matrix

/-- **The commutant of a cyclic matrix.** -/
theorem commutant_cyclic {K : Type*} [Field K] {r : ℕ} (A φ : Matrix (Fin r) (Fin r) K) (v : Fin r → K)
    (hcyc : Submodule.span K (Set.range fun i : Fin r => (A ^ (i : ℕ)) *ᵥ v) = ⊤) (hcomm : φ * A = A * φ) :
    ∃ c : Fin r → K, φ = ∑ i, c i • A ^ (i : ℕ) := by
  have hmem : φ *ᵥ v ∈ Submodule.span K (Set.range fun i : Fin r => (A ^ (i : ℕ)) *ᵥ v) := by
    rw [hcyc]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
  refine ⟨c, ?_⟩
  have hpow : ∀ k : ℕ, φ * A ^ k = A ^ k * φ := fun k => (Commute.pow_right hcomm k)
  apply Matrix.toLin'.injective
  refine LinearMap.ext_on_range hcyc fun i => ?_
  simp only [Matrix.toLin'_apply]
  rw [Matrix.mulVec_mulVec, hpow, ← Matrix.mulVec_mulVec, ← hc, Matrix.sum_mulVec, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_add, Matrix.smul_mul, ← pow_add,
    add_comm, Matrix.smul_mulVec]

/-- The Toeplitz matrix of the power sums `s`, at step `n`: `s(n · |i − j|)`. -/
def tG (s : ℕ → ℚ) (n : ℕ) {r : ℕ} (i j : Fin r) : ℚ := s (n * (((i : ℕ) - j) + ((j : ℕ) - i)))

theorem tG_symm (s : ℕ → ℚ) (n : ℕ) {r : ℕ} (i j : Fin r) : tG s n i j = tG s n j i := by
  unfold tG; rw [add_comm]

/-- The Toeplitz entries are the power sums of the `λ^n`, as integer powers. -/
theorem tG_complex {r : ℕ} (s : ℕ → ℚ) (n : ℕ) (lam : Fin r → ℂ) (hu : ∀ k, ‖lam k‖ = 1)
    (hsl : ∀ k, (s k : ℂ) = ∑ j, lam j ^ k) (i j : Fin r) :
    ((tG s n i j : ℚ) : ℂ) = ∑ k, (lam k ^ n) ^ (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) := by
  unfold tG
  by_cases h : (i : ℕ) ≤ j
  · rw [show ((i : ℕ) - j) + ((j : ℕ) - i) = (j : ℕ) - i by omega, hsl]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = (((j : ℕ) - i : ℕ) : ℤ) by omega, zpow_natCast, ← pow_mul]
  · rw [show ((i : ℕ) - j) + ((j : ℕ) - i) = (i : ℕ) - j by omega]
    have hconj : ((s (n * ((i : ℕ) - j)) : ℚ) : ℂ) = starRingEnd ℂ ((s (n * ((i : ℕ) - j)) : ℚ) : ℂ) := by
      rw [show ((s (n * ((i : ℕ) - j)) : ℚ) : ℂ) = (((s (n * ((i : ℕ) - j)) : ℚ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.conj_ofReal]
    rw [hconj, hsl, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hu' : ‖lam k ^ n‖ = 1 := by rw [norm_pow, hu k, one_pow]
    have hinv : (lam k ^ n)⁻¹ = starRingEnd ℂ (lam k ^ n) := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hu']
      simp
    rw [show ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = -(((i : ℕ) - j : ℕ) : ℤ) by omega, _root_.zpow_neg, zpow_natCast,
      ← inv_pow, hinv, ← map_pow, ← pow_mul]

/-- **Purity makes the Toeplitz form positive definite on rational vectors.** -/
theorem toeplitz_definite {r : ℕ} (s : ℕ → ℚ) (n : ℕ) (lam : Fin r → ℂ) (hu : ∀ k, ‖lam k‖ = 1)
    (hsl : ∀ k, (s k : ℂ) = ∑ j, lam j ^ k) (hinj : Function.Injective fun j => lam j ^ n) (c : Fin r → ℚ)
    (hc : c ≠ 0) : 0 < ∑ i, ∑ j, c i * c j * tG s n i j := by
  set μ : Fin r → ℂ := fun k => lam k ^ n with hμ
  have hu' : ∀ k, ‖μ k‖ = 1 := fun k => by rw [hμ, norm_pow, hu k, one_pow]
  have hT := PurityToeplitz.toeplitz_sum (fun i => (c i : ℝ)) μ hu'
  set f : Fin r → ℂ := fun k => ∑ i, (((c i : ℝ)) : ℂ) * μ k ^ (i : ℕ) with hf
  have key : ((∑ i, ∑ j, c i * c j * tG s n i j : ℚ) : ℂ) = ∑ k, ((Complex.normSq (f k) : ℝ) : ℂ) := by
    rw [← hT]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [tG_complex s n lam hu hsl i j]
  have hreal : ((∑ i, ∑ j, c i * c j * tG s n i j : ℚ) : ℝ) = ∑ k, Complex.normSq (f k) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_ratCast, key]
  have hnn : 0 ≤ ∑ k, Complex.normSq (f k) := Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  rcases lt_or_eq_of_le hnn with hpos | hzero
  · have : (0 : ℝ) < ((∑ i, ∑ j, c i * c j * tG s n i j : ℚ) : ℝ) := by rw [hreal]; exact hpos
    exact_mod_cast this
  · exfalso
    have hfk : ∀ k, f k = 0 := by
      intro k
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (f k))).mp hzero.symm k
        (Finset.mem_univ k)
      exact Complex.normSq_eq_zero.mp this
    have hdet : (Matrix.vandermonde μ).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hinj
    have hv : (Matrix.vandermonde μ) *ᵥ (fun i => (((c i : ℝ)) : ℂ)) = 0 := by
      funext k
      rw [Pi.zero_apply, ← hfk k]
      simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, hf]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
    apply hc
    funext i
    have := congrFun h0 i
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero, Rat.cast_eq_zero] at this
    exact this

/-- The cup product on `T ⊗ T = End(T)`: `B φ ψ = tr(φ · ψ*)`, `ψ* = Q⁻¹ψᵀQ`. -/
def B {K : Type*} [Field K] {r : ℕ} (Q Qi : Matrix (Fin r) (Fin r) K) (φ ψ : Matrix (Fin r) (Fin r) K) : K :=
  trace (φ * (Qi * ψᵀ * Q))

theorem adj_pow {K : Type*} [Field K] {r : ℕ} (Q Qi π : Matrix (Fin r) (Fin r) K) (hQ' : Q * Qi = 1) (b : ℕ) :
    Qi * (π ^ b)ᵀ * Q = (Qi * πᵀ * Q) ^ b := by
  induction b with
  | zero => simp [mul_eq_one_comm.mp hQ']
  | succ b ih =>
    rw [pow_succ, transpose_mul, pow_succ', ← ih]
    calc Qi * (πᵀ * (π ^ b)ᵀ) * Q = Qi * πᵀ * (Q * Qi) * (π ^ b)ᵀ * Q := by
          rw [hQ', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Qi * πᵀ * Q * (Qi * (π ^ b)ᵀ * Q) := by simp only [Matrix.mul_assoc]

/-- The cup product of two Frobenius powers. -/
theorem B_pow {K : Type*} [Field K] {r : ℕ} (Q Qi π : Matrix (Fin r) (Fin r) K) (hQ : Qi * Q = 1)
    (hQ' : Q * Qi = 1) (horth : πᵀ * Q * π = Q) (s : ℕ → ℚ) (hs : ∀ k, trace (π ^ k) = (s k : K)) (a b : ℕ) :
    B Q Qi (π ^ a) (π ^ b) = (s ((a - b) + (b - a)) : K) := by
  set P' := Qi * πᵀ * Q with hP'
  have hl : P' * π = 1 := by
    rw [hP']
    calc Qi * πᵀ * Q * π = Qi * (πᵀ * Q * π) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [horth, hQ]
  have hr : π * P' = 1 := mul_eq_one_comm.mp hl
  have hcancel : ∀ m : ℕ, π ^ m * P' ^ m = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc π ^ (m + 1) * P' ^ (m + 1) = π ^ m * (π * P') * P' ^ m := by
            rw [pow_succ, pow_succ']; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hr, Matrix.mul_one, ih]
  have htrP : ∀ m : ℕ, trace (P' ^ m) = (s m : K) := by
    intro m
    rw [hP', ← adj_pow Q Qi π hQ' m, trace_mul_comm, ← Matrix.mul_assoc, hQ', Matrix.one_mul, trace_transpose,
      hs]
  unfold B
  rw [adj_pow Q Qi π hQ' b, ← hP']
  by_cases h : a ≤ b
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add P', ← Matrix.mul_assoc, hcancel, Matrix.one_mul, htrP]
    congr 2
    omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt (not_le.mp h))
    rw [add_comm b m, pow_add π, Matrix.mul_assoc, hcancel, Matrix.mul_one, hs]
    congr 2
    omega

theorem B_sum_left {K : Type*} [Field K] {r : ℕ} (Q Qi : Matrix (Fin r) (Fin r) K) (c : Fin r → K)
    (M : Fin r → Matrix (Fin r) (Fin r) K) (N : Matrix (Fin r) (Fin r) K) :
    B Q Qi (∑ i, c i • M i) N = ∑ i, c i * B Q Qi (M i) N := by
  unfold B
  rw [Finset.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul]

theorem B_sum_right {K : Type*} [Field K] {r : ℕ} (Q Qi : Matrix (Fin r) (Fin r) K) (c : Fin r → K)
    (M : Matrix (Fin r) (Fin r) K) (N : Fin r → Matrix (Fin r) (Fin r) K) :
    B Q Qi M (∑ i, c i • N i) = ∑ i, c i * B Q Qi M (N i) := by
  unfold B
  rw [transpose_sum, Matrix.mul_sum, Finset.sum_mul, Matrix.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]

/-- **The End-type theorem.** Every nonzero algebraic class of `T ⊗ T` has positive square. -/
theorem endtype_alg_pos {K : Type*} [Field K] [CharZero K] {r : ℕ} (Q Qi π : Matrix (Fin r) (Fin r) K)
    (hQ : Qi * Q = 1) (hQ' : Q * Qi = 1) (horth : πᵀ * Q * π = Q) (Z : Set (Matrix (Fin r) (Fin r) K)) (n : ℕ)
    (hcomm : ∀ φ ∈ Z, φ * π ^ n = π ^ n * φ) (he : ∀ i : Fin r, π ^ (n * i) ∈ Z)
    (hrat : ∀ φ ∈ Z, ∀ ψ ∈ Z, ∃ t : ℚ, B Q Qi φ ψ = (t : K)) (v : Fin r → K)
    (hcyc : Submodule.span K (Set.range fun i : Fin r => ((π ^ n) ^ (i : ℕ)) *ᵥ v) = ⊤) (s : ℕ → ℚ)
    (hs : ∀ k, trace (π ^ k) = (s k : K)) (lam : Fin r → ℂ) (hu : ∀ k, ‖lam k‖ = 1)
    (hsl : ∀ k, (s k : ℂ) = ∑ j, lam j ^ k) (hinj : Function.Injective fun j => lam j ^ n) :
    ∀ φ ∈ Z, φ ≠ 0 → ∃ t : ℚ, 0 < t ∧ B Q Qi φ φ = (t : K) := by
  intro φ hφ h0
  obtain ⟨c, hc⟩ := commutant_cyclic (π ^ n) φ v hcyc (hcomm φ hφ)
  have hpw : ∀ i : Fin r, (π ^ n) ^ (i : ℕ) = π ^ (n * i) := fun i => (pow_mul π n i).symm
  simp_rw [hpw] at hc
  have hBe : ∀ i j : Fin r, B Q Qi (π ^ (n * i)) (π ^ (n * j)) = (tG s n i j : K) := by
    intro i j
    rw [B_pow Q Qi π hQ hQ' horth s hs]
    unfold tG
    congr 2
    rw [Nat.mul_add, Nat.mul_sub, Nat.mul_sub]
  choose t ht using fun j : Fin r => hrat φ hφ (π ^ (n * j)) (he j)
  have hrow : ∀ j, ∑ i, c i * (tG s n i j : K) = (t j : K) := by
    intro j
    rw [← ht j, hc, B_sum_left]
    exact Finset.sum_congr rfl fun i _ => by rw [hBe]
  set Gq : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun i j => tG s n i j with hGq
  have hquad : ∀ w : Fin r → ℚ, ∑ i, ∑ j, w i * w j * tG s n i j = w ⬝ᵥ (Gq *ᵥ w) := by
    intro w
    simp only [dotProduct, Matrix.mulVec, hGq, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hdet : Gq.det ≠ 0 := by
    intro hd
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have := toeplitz_definite s n lam hu hsl hinj w hw0
    rw [hquad, hw, dotProduct_zero] at this
    exact lt_irrefl _ this
  set c' : Fin r → ℚ := Gq⁻¹ *ᵥ t with hc'
  have hGc' : Gq *ᵥ c' = t := by
    rw [hc', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  set GK : Matrix (Fin r) (Fin r) K := Gq.map (Rat.castHom K) with hGK
  have hGKdet : GK.det ≠ 0 := by
    have : (Gq.map (Rat.castHom K)).det = (Rat.castHom K) Gq.det := by rw [RingHom.map_det]; rfl
    rw [hGK, this]
    exact (map_ne_zero _).mpr hdet
  have h1 : GK *ᵥ c = fun j => (t j : K) := by
    funext j
    rw [← hrow j]
    simp only [Matrix.mulVec, dotProduct, hGK, Matrix.map_apply, hGq, Matrix.of_apply, Rat.coe_castHom]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tG_symm, mul_comm]
  have h2 : GK *ᵥ (fun i => (c' i : K)) = fun j => (t j : K) := by
    funext j
    rw [hGK, show (fun i => (c' i : K)) = (Rat.castHom K) ∘ c' from rfl, ← RingHom.map_mulVec, hGc']
    rfl
  have hcc : c = fun i => (c' i : K) := by
    have : GK *ᵥ (c - fun i => (c' i : K)) = 0 := by rw [Matrix.mulVec_sub, h1, h2, sub_self]
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hGKdet this)
  have hc'0 : c' ≠ 0 := by
    intro hz
    apply h0
    rw [hc, hcc, hz]
    simp
  refine ⟨∑ i, ∑ j, c' i * c' j * tG s n i j, toeplitz_definite s n lam hu hsl hinj c' hc'0, ?_⟩
  rw [hc, B_sum_left]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [B_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hBe, hcc]
  ring

end GaiMua.Research.StandardConjectures.EndTypeAlg
