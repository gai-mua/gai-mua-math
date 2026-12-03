import GaiMua.Research.StandardConjectures.EndDescent

/-!
# Twisted purity: the End-type world with a group of automorphisms (M5, P5.5; special sextic fourfolds)

Let a finite group `μ` act on a surface `S` and let `T` be the transcendental part of `H²(S)`. The Frobenius `π` and
`μ` commute (`μ` defined over `F_q`). The classes `e_α = g_α π^{i_α}` (graph of `g_α ∘ F^{i_α}`, cut to `T ⊗ T`) have
intersection numbers `tr(g_α g_β⁻¹ π^{i_α − i_β})`. On a joint eigenbasis these are `Σ_k χ_k(g_α) χ_k(g_β)⁻¹ λ_k^{i_α − i_β}`.
The characters `χ_k` have absolute value one because `μ` is finite, and the eigenvalues `λ_k` by purity. So the
matrix is the Gram matrix `Σ_k conj(w_kα) w_kβ` of the vectors `w_kα = χ_k(g_α) λ_k^{i_α}`.

* `herm_gram` — a matrix `d · Σ_k conj(w_kα) w_kβ` with `d > 0` is positive semidefinite, and a vector of value zero
  lies in its radical. This is the core, for any finite index set.
* `twisted_purity_hodge` — on the span of the classes `e_α`, with the numerical classes nondegenerate, the form is
  positive definite.

The application is the join `X_f = {f(x₀, x₁, x₂) = f(x₃, x₄, x₅)} ⊂ P⁵` of a smooth plane curve `C_f` of degree `m` with
itself. It is dominated by `S_f × S_f / μ_m`, `S_f = {z^m = f(x)}` (Shioda–Katsura), and
`H⁴_prim(X_f) ≅ [H²_prim(S_f)^{⊗2}]^{μ_m} ⊕ H¹(C_f)^{⊗2}(−1)`. The first summand is the `μ_m`-equivariant End-type
world of `S_f`. For `m = 6` this is a sextic fourfold, with `h^{4,0} = 1` and a non-abelian motive.
-/

namespace GaiMua.Research.StandardConjectures.JoinPurity

/-- **The Hermitian Gram core.** -/
theorem herm_gram {ι : Type*} [Fintype ι] {r : ℕ} (G : ι → ι → ℚ) (d : ℚ) (hd : 0 < d) (w : Fin r → ι → ℂ)
    (hG : ∀ a b, (G a b : ℂ) = (d : ℂ) * ∑ k, starRingEnd ℂ (w k a) * w k b) (c : ι → ℚ) :
    0 ≤ ∑ a, ∑ b, c a * c b * G a b ∧ (∑ a, ∑ b, c a * c b * G a b = 0 → ∀ b, ∑ a, c a * G a b = 0) := by
  set f : Fin r → ℂ := fun k => ∑ a, (c a : ℂ) * w k a with hf
  have hconj : ∀ k, starRingEnd ℂ (f k) = ∑ a, (c a : ℂ) * starRingEnd ℂ (w k a) := by
    intro k
    simp [hf, map_sum, map_mul]
  have hk : ∀ k, ((Complex.normSq (f k) : ℝ) : ℂ) =
      ∑ a, ∑ b, ((c a : ℂ) * starRingEnd ℂ (w k a)) * ((c b : ℂ) * w k b) := by
    intro k
    rw [Complex.normSq_eq_conj_mul_self, hconj, Finset.sum_mul_sum]
  have key : ((∑ a, ∑ b, c a * c b * G a b : ℚ) : ℂ) = (d : ℂ) * ∑ k, ((Complex.normSq (f k) : ℝ) : ℂ) := by
    calc ((∑ a, ∑ b, c a * c b * G a b : ℚ) : ℂ)
        = ∑ a, ∑ b, ∑ k, (d : ℂ) * (((c a : ℂ) * starRingEnd ℂ (w k a)) * ((c b : ℂ) * w k b)) := by
          push_cast
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hG, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ = ∑ k, ∑ a, ∑ b, (d : ℂ) * (((c a : ℂ) * starRingEnd ℂ (w k a)) * ((c b : ℂ) * w k b)) := by
          rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
          exact Finset.sum_comm
      _ = (d : ℂ) * ∑ k, ((Complex.normSq (f k) : ℝ) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hk, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
  have hreal : ((∑ a, ∑ b, c a * c b * G a b : ℚ) : ℝ) = (d : ℝ) * ∑ k, Complex.normSq (f k) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_ratCast, Complex.ofReal_ratCast, key]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ ∑ k, Complex.normSq (f k) := Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
    have : (0 : ℝ) ≤ ((∑ a, ∑ b, c a * c b * G a b : ℚ) : ℝ) := by rw [hreal]; positivity
    exact_mod_cast this
  · intro h0 b
    have hs : ∑ k, Complex.normSq (f k) = 0 := by
      have : (d : ℝ) * ∑ k, Complex.normSq (f k) = 0 := by rw [← hreal, h0]; simp
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hdR.ne'
      · exact h
    have hfk : ∀ k, f k = 0 := by
      intro k
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (f k))).mp hs k
        (Finset.mem_univ k)
      exact Complex.normSq_eq_zero.mp this
    have hc : ((∑ a, c a * G a b : ℚ) : ℂ) = 0 := by
      push_cast
      simp_rw [hG, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have e : ∀ a, (c a : ℂ) * ((d : ℂ) * (starRingEnd ℂ (w k a) * w k b)) =
          (d : ℂ) * w k b * ((c a : ℂ) * starRingEnd ℂ (w k a)) := fun a => by ring
      simp_rw [e]
      rw [← Finset.mul_sum, ← hconj, hfk k, map_zero, mul_zero]
    exact_mod_cast hc

/-- **Twisted purity.** The classes `e_α`, the characters `χ_kα` and the Frobenius eigenvalues `λ_k` of unit modulus,
`G αβ = d · Σ_k χ_kα⁻¹ χ_kβ λ_k^{i_β − i_α}`. -/
theorem twisted_purity_hodge {V : Type*} [AddCommGroup V] [Module ℚ V] (q : LinearMap.BilinForm ℚ V) {ι : Type*}
    [Fintype ι] {r : ℕ} (e : ι → V) (G : ι → ι → ℚ) (d : ℚ) (hd : 0 < d) (lam : Fin r → ℂ) (chi : Fin r → ι → ℂ)
    (ex : ι → ℕ) (hu : ∀ k, ‖lam k‖ = 1) (hchi : ∀ k a, ‖chi k a‖ = 1) (hq : ∀ a b, q (e a) (e b) = G a b)
    (hG : ∀ a b, (G a b : ℂ) = (d : ℂ) * ∑ k, (chi k a)⁻¹ * chi k b * lam k ^ (((ex b : ℕ) : ℤ) - ((ex a : ℕ) : ℤ)))
    (hnd : ∀ y ∈ Submodule.span ℚ (Set.range e), y ≠ 0 → ∃ b, q y (e b) ≠ 0) :
    ∀ y ∈ Submodule.span ℚ (Set.range e), y ≠ 0 → 0 < q y y := by
  have hinv : ∀ z : ℂ, ‖z‖ = 1 → z⁻¹ = starRingEnd ℂ z := by
    intro z hz
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
    simp
  set w : Fin r → ι → ℂ := fun k a => chi k a * lam k ^ (ex a) with hw
  have hG' : ∀ a b, (G a b : ℂ) = (d : ℂ) * ∑ k, starRingEnd ℂ (w k a) * w k b := by
    intro a b
    rw [hG]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PurityToeplitz.zpow_unit _ (hu k), hinv _ (hchi k a), hw]
    simp only [map_mul, map_pow]
    ring
  intro y hy h0
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hy
  have hlin : ∀ b, q y (e b) = ∑ a, c a * G a b := by
    intro b
    rw [← hc]
    simp [map_sum, LinearMap.sum_apply, map_smul, hq]
  have hqq : q y y = ∑ a, ∑ b, c a * c b * G a b := by
    calc q y y = q y (∑ b, c b • e b) := by rw [hc]
      _ = ∑ b, c b * q y (e b) := by simp [map_sum, map_smul]
      _ = ∑ b, c b * ∑ a, c a * G a b := by simp_rw [hlin]
      _ = ∑ a, ∑ b, c a * c b * G a b := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  obtain ⟨hpos, hzero⟩ := herm_gram G d hd w hG' c
  rcases lt_or_eq_of_le hpos with h | h
  · rw [hqq]; exact h
  · exfalso
    obtain ⟨b, hb⟩ := hnd y hy h0
    exact hb (by rw [hlin]; exact hzero h.symm b)

/-- **Nonempty instance (G-NONVACUOUS)**: one class, the character `−1`, the eigenvalue `i`, `Q(e, e) = 2`. -/
theorem twisted_nonvacuous :
    ∀ y ∈ Submodule.span ℚ (Set.range ![(1 : ℚ)]), y ≠ 0 → 0 < ((2 : ℚ) • LinearMap.mul ℚ ℚ) y y :=
  twisted_purity_hodge ((2 : ℚ) • LinearMap.mul ℚ ℚ) ![1] (fun _ _ => 2) 1 one_pos ![Complex.I, -Complex.I]
    (fun _ _ => -1) (fun _ => 0) (fun k => by fin_cases k <;> simp) (fun _ _ => by simp)
    (fun a b => by fin_cases a; fin_cases b; simp)
    (fun a b => by fin_cases a; fin_cases b; simp)
    (fun y _ hy => ⟨0, by simp [hy]⟩)

end GaiMua.Research.StandardConjectures.JoinPurity
