import GaiMua.Research.StandardConjectures.CMTransfer

/-!
# Purity as an archimedean positivity source: the Toeplitz form of Frobenius (M5, P5.2; layer three of plan v5)

Let `T` be a piece of `H²(S̄, ℚ_ℓ(1))` of a surface `S` over `F_q` that is stable under the Frobenius `π`, for
instance the transcendental part, the orthogonal complement of the Néron–Severi classes. `π` is an isometry of the cup
product. Let `e_i` be the class in `T ⊗ T` of the correspondence `π^i`, cut by the algebraic Künneth projectors
(Katz–Messing). Then `Q(e_i, e_j) = tr(π^{j−i} | T) = Σ_k λ_k^{j−i}`, where `λ_k` are the roots of the characteristic
polynomial of `π` on `T`, a polynomial with rational coefficients (Grothendieck–Lefschetz). **Deligne's purity**
says that `|λ_k| = 1` under every complex embedding after the twist. This is an archimedean statement, and it is the
only input below besides linear algebra.

* `toeplitz_sum` — `Σ_{i,j} c_i c_j Σ_k λ_k^{j−i} = Σ_k |Σ_i c_i λ_k^i|²` on the unit circle.
* `purity_gram` — the Gram matrix of the Frobenius powers is positive semidefinite, and a vector of value zero lies in
  its radical. **No semisimplicity of Frobenius is needed**: only traces enter (compare `Rosati.rosati_weil`, which
  assumes a Weil polarization, that is, `π` orthogonalizable).
* `purity_hodge` — on the span of the Frobenius classes, with the numerical classes nondegenerate, the form is
  positive definite. The similitude factor `d > 0` covers pullbacks along dominant maps.
* `nogo_impure` — the archimedean input is essential: for the roots `2, 1/2` (an isometry of an indefinite plane,
  not pure) the same Gram matrix takes the value `−1`.

The local data cannot replace this input in corank `≥ 4` (T2-A-29). The unknown archimedean signs of `T` enter the
form of `T ⊗ T` squared, so they cancel. This is the mechanism of the End-type world.
-/

namespace GaiMua.Research.StandardConjectures.PurityToeplitz

open Complex

/-- On the unit circle, `z ^ (j − i) = conj z ^ i · z ^ j`. -/
theorem zpow_unit (z : ℂ) (hz : ‖z‖ = 1) (i j : ℕ) :
    z ^ ((j : ℤ) - (i : ℤ)) = (starRingEnd ℂ z) ^ i * z ^ j := by
  have h0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  have hinv : z⁻¹ = starRingEnd ℂ z := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
    simp
  rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast, div_eq_mul_inv, ← inv_pow, hinv, mul_comm]

/-- **The Toeplitz identity.** -/
theorem toeplitz_sum {n r : ℕ} (c : Fin n → ℝ) (lam : Fin r → ℂ) (hu : ∀ k, ‖lam k‖ = 1) :
    (∑ i, ∑ j, (c i : ℂ) * c j * ∑ k, lam k ^ (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))) =
      ∑ k, ((Complex.normSq (∑ i, (c i : ℂ) * lam k ^ (i : ℕ)) : ℝ) : ℂ) := by
  have hconj : ∀ k, (starRingEnd ℂ) (∑ i, (c i : ℂ) * lam k ^ (i : ℕ)) =
      ∑ i, (c i : ℂ) * (starRingEnd ℂ (lam k)) ^ (i : ℕ) := by
    intro k
    simp [map_sum, map_mul, map_pow, Complex.conj_ofReal]
  calc (∑ i, ∑ j, (c i : ℂ) * c j * ∑ k, lam k ^ (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)))
      = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin r,
          (c i : ℂ) * (starRingEnd ℂ (lam k)) ^ (i : ℕ) * ((c j : ℂ) * lam k ^ (j : ℕ)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [zpow_unit _ (hu k)]
        ring
    _ = ∑ k : Fin r, ∑ i : Fin n, ∑ j : Fin n,
          (c i : ℂ) * (starRingEnd ℂ (lam k)) ^ (i : ℕ) * ((c j : ℂ) * lam k ^ (j : ℕ)) := by
        rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
        exact Finset.sum_comm
    _ = ∑ k, ((Complex.normSq (∑ i, (c i : ℂ) * lam k ^ (i : ℕ)) : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.normSq_eq_conj_mul_self, hconj, Finset.sum_mul_sum]

/-- **Purity makes the Gram matrix of the Frobenius classes positive semidefinite** (similitude factor `d > 0`). -/
theorem purity_gram {n r : ℕ} (G : Fin n → Fin n → ℚ) (d : ℚ) (hd : 0 < d) (lam : Fin r → ℂ)
    (hu : ∀ k, ‖lam k‖ = 1)
    (hG : ∀ i j, (G i j : ℂ) = (d : ℂ) * ∑ k, lam k ^ (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))) (c : Fin n → ℚ) :
    0 ≤ ∑ i, ∑ j, c i * c j * G i j ∧ (∑ i, ∑ j, c i * c j * G i j = 0 → ∀ j, ∑ i, c i * G i j = 0) := by
  set f : Fin r → ℂ := fun k => ∑ i, ((c i : ℝ) : ℂ) * lam k ^ (i : ℕ) with hf
  have key : ((∑ i, ∑ j, c i * c j * G i j : ℚ) : ℂ) = (d : ℂ) * ∑ k, ((Complex.normSq (f k) : ℝ) : ℂ) := by
    have h := toeplitz_sum (fun i => (c i : ℝ)) lam hu
    beta_reduce at h
    rw [show (∑ k, ((Complex.normSq (f k) : ℝ) : ℂ)) =
      ∑ k, ((Complex.normSq (∑ i, (((c i : ℝ)) : ℂ) * lam k ^ (i : ℕ)) : ℝ) : ℂ) from rfl, ← h]
    push_cast
    simp_rw [hG]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hreal : ((∑ i, ∑ j, c i * c j * G i j : ℚ) : ℝ) = (d : ℝ) * ∑ k, Complex.normSq (f k) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_ratCast, Complex.ofReal_ratCast, key]
  have hnn : 0 ≤ ∑ k, Complex.normSq (f k) := Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨?_, ?_⟩
  · have : (0 : ℝ) ≤ ((∑ i, ∑ j, c i * c j * G i j : ℚ) : ℝ) := by rw [hreal]; positivity
    exact_mod_cast this
  · intro h0 j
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
    have hc : ((∑ i, c i * G i j : ℚ) : ℂ) = 0 := by
      push_cast
      simp_rw [hG]
      have e : ∀ i : Fin n, (c i : ℂ) * ((d : ℂ) * ∑ k, lam k ^ (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))) =
          ∑ k, (d : ℂ) * lam k ^ (j : ℕ) * ((c i : ℂ) * (starRingEnd ℂ (lam k)) ^ (i : ℕ)) := by
        intro i
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [zpow_unit _ (hu k)]
        ring
      simp_rw [e]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.mul_sum]
      have : ∑ i, (c i : ℂ) * (starRingEnd ℂ (lam k)) ^ (i : ℕ) = starRingEnd ℂ (f k) := by
        simp [hf, map_sum, map_mul, map_pow]
      rw [this, hfk k, map_zero, mul_zero]
    exact_mod_cast hc

/-- **Hodge type on the Frobenius classes.** -/
theorem purity_hodge {V : Type*} [AddCommGroup V] [Module ℚ V] (q : LinearMap.BilinForm ℚ V) {n r : ℕ}
    (e : Fin n → V) (G : Fin n → Fin n → ℚ) (d : ℚ) (hd : 0 < d) (lam : Fin r → ℂ) (hu : ∀ k, ‖lam k‖ = 1)
    (hq : ∀ i j, q (e i) (e j) = G i j)
    (hG : ∀ i j, (G i j : ℂ) = (d : ℂ) * ∑ k, lam k ^ (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)))
    (hnd : ∀ y ∈ Submodule.span ℚ (Set.range e), y ≠ 0 → ∃ j, q y (e j) ≠ 0) :
    ∀ y ∈ Submodule.span ℚ (Set.range e), y ≠ 0 → 0 < q y y := by
  intro y hy h0
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hy
  have hlin : ∀ j, q y (e j) = ∑ i, c i * G i j := by
    intro j
    rw [← hc]
    simp [map_sum, LinearMap.sum_apply, map_smul, hq]
  have hqq : q y y = ∑ i, ∑ j, c i * c j * G i j := by
    calc q y y = q y (∑ j, c j • e j) := by rw [hc]
      _ = ∑ j, c j * q y (e j) := by simp [map_sum, map_smul]
      _ = ∑ j, c j * ∑ i, c i * G i j := by simp_rw [hlin]
      _ = ∑ i, ∑ j, c i * c j * G i j := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨hpos, hzero⟩ := purity_gram G d hd lam hu hG c
  rcases lt_or_eq_of_le hpos with h | h
  · rw [hqq]; exact h
  · exfalso
    obtain ⟨j, hj⟩ := hnd y hy h0
    exact hj (by rw [hlin]; exact hzero h.symm j)

/-! ## The archimedean input is essential -/

/-- The roots `2, 1/2`: an isometry of a hyperbolic plane, not pure. -/
noncomputable def lamImp : Fin 2 → ℂ := ![2, 1 / 2]

/-- Its Toeplitz Gram matrix. -/
def gImp : Fin 2 → Fin 2 → ℚ := ![![2, 5 / 2], ![5 / 2, 2]]

/-- **No-go (certified)**: without purity the Gram matrix of the Frobenius powers is indefinite. -/
theorem nogo_impure : (∀ i j, (gImp i j : ℂ) = ((1 : ℚ) : ℂ) * ∑ k, lamImp k ^ (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))) ∧
    ‖lamImp 0‖ ≠ 1 ∧ ∑ i, ∑ j, ![(1 : ℚ), -1] i * ![(1 : ℚ), -1] j * gImp i j < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [gImp, lamImp, Fin.sum_univ_two] <;> norm_num
  · simp [lamImp]
  · norm_num [gImp, Fin.sum_univ_two]

/-- **Nonempty instance (G-NONVACUOUS)**: the roots `i, −i`, one Frobenius class with `Q(e, e) = 2`. -/
theorem purity_nonvacuous :
    ∀ y ∈ Submodule.span ℚ (Set.range ![(1 : ℚ)]), y ≠ 0 → 0 < ((2 : ℚ) • LinearMap.mul ℚ ℚ) y y :=
  purity_hodge ((2 : ℚ) • LinearMap.mul ℚ ℚ) ![1] (fun _ _ => 2) 1 one_pos ![Complex.I, -Complex.I]
    (fun k => by fin_cases k <;> simp)
    (fun i j => by fin_cases i; fin_cases j; simp)
    (fun i j => by fin_cases i; fin_cases j; simp)
    (fun y _ hy => ⟨0, by simp [hy]⟩)

end GaiMua.Research.StandardConjectures.PurityToeplitz
