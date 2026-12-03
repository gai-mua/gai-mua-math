module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import GaiMua.Core.Method.Families.AuxFunction
public import GaiMua.Core.Method.Families.Amplify
public import GaiMua.Core.Method.Families.Positivity
public import GaiMua.Core.Method.Families.Bootstrap

/-!
# Historical instances of the four proved families, instantiated with certified components (A2)

Two instances per family, each obtained from the family's soundness metatheorem with every role certified by a
kernel-checked proof or a re-run computation. Where an instance is at toy scale, it says so: the method is shown
working with certified parts, not a new result.

| Family | Instance | Certified parts |
|---|---|---|
| AuxFunction | Dvir's Kakeya bound in `𝔽₃²` (toy scale) | the six monomials of degree ≤ 2; evaluation on a Kakeya set of 7 points; the size principle by a left inverse over `𝔽₃`, checked by computation (not Dvir's line argument) |
| AuxFunction | Stepanov's existence step (Siegel's lemma, linear form) | `exists_aux`: the existence mode, general; used by K4-St |
| Amplify | a power-bounded matrix has its real eigenvalues in `[−1, 1]` | `(Aᵏ v) = λᵏ v`; a uniform bound on one coordinate of the orbit |
| Amplify | the moment lemma of Deligne type: moments `Σ αᵢⁿ ≤ C βⁿ` for all `n` bound every `αᵢ` by `β` | `αᵢⁿ ≤ Σ αⁿ` |
| Positivity | Cauchy–Schwarz for finite sums | the form `Σ (r fᵢ + s gᵢ)²` |
| Positivity | Weil's point-count bound through Castelnuovo–Severi | the positivity of the intersection form is a literature input (E10); K4 track |
| Bootstrap | the nested radical `√(2 + √(2 + …)) = 2` (discrete) | monotone, start, ceiling `2`, continuity |
| Bootstrap | the quadratic bootstrap `u ≤ A + ε u²`, `8 ε A ≤ 1` ⇒ `u ≤ 2A` (continuity) | improvement from `u ≤ 4A` to `u ≤ 2A` |
-/

@[expose] public section

open Set Filter Topology Matrix

namespace GaiMua.Method.Instances

/-! ## AuxFunction: Dvir's Kakeya bound at toy scale -/

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- A Kakeya set of `𝔽₃²`: a line in each of the four directions `(1,0), (0,1), (1,1), (1,2)`, seven points (the
minimum for `q = 3`). -/
def kakeya : Fin 7 → ZMod 3 × ZMod 3 := ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 2)]

/-- The values of the six monomials `1, x, y, x², xy, y²` at the points of the set. -/
def evalMat : Matrix (Fin 7) (Fin 6) (ZMod 3) :=
  Matrix.of fun i j => ![1, (kakeya i).1, (kakeya i).2, (kakeya i).1 ^ 2, (kakeya i).1 * (kakeya i).2, (kakeya i).2 ^ 2] j

/-- A left inverse of the evaluation, the certificate of the size principle at toy scale. -/
def leftInv : Matrix (Fin 6) (Fin 7) (ZMod 3) :=
  !![1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 2, 0, 1, 0; 0, 2, 1, 0, 0, 0, 0; 2, 0, 0, 2, 0, 2, 0; 1, 2, 0, 2, 1, 0, 0;
    2, 2, 2, 0, 0, 0, 0]

theorem leftInv_mul : leftInv * evalMat = 1 := by decide

/-- The instance: polynomials of degree ≤ 2 in two variables, evaluated on the Kakeya set. -/
def dvirToy : AuxFunction.Inst (ZMod 3) (Fin 6 → ZMod 3) (Fin 7 → ZMod 3) := ⟨Matrix.mulVecLin evalMat, 6, 7⟩

theorem dvirToy_aux : AuxFunction.a0 dvirToy := ⟨inferInstance, by simp [dvirToy]⟩
theorem dvirToy_cond : AuxFunction.a1 dvirToy := ⟨inferInstance, by simp [dvirToy]⟩

theorem dvirToy_size : AuxFunction.a2 dvirToy := by
  intro v hv
  have hv' : evalMat *ᵥ v = 0 := hv
  have : leftInv *ᵥ (evalMat *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, leftInv_mul, Matrix.one_mulVec]
  rw [← this, hv', Matrix.mulVec_zero]

/-- **Dvir's bound at toy scale.** A nonzero polynomial of degree ≤ 2 cannot vanish on the Kakeya set (certified by
the left inverse), so the set has at least as many points as there are monomials: `6 ≤ 7`. -/
@[gaimua_req "GM-MCL-001"]
theorem dvir_toy : dvirToy.N ≤ dvirToy.c :=
  AuxFunction.sound dvirToy (certified3.2 ⟨dvirToy_aux, dvirToy_cond, dvirToy_size⟩)

/-! ## Positivity: Cauchy–Schwarz -/

variable {n : ℕ}

def csInst (f g : Fin n → ℝ) : Positivity.Inst ℝ :=
  ⟨∑ i, f i ^ 2, 2 * ∑ i, f i * g i, ∑ i, g i ^ 2, 2 * ∑ i, f i * g i⟩

theorem cs_form_nonneg (f g : Fin n → ℝ) : Positivity.c0 (csInst f g) := by
  intro r s
  have e : Positivity.form (csInst f g) r s = ∑ i, (r * f i + s * g i) ^ 2 := by
    simp only [Positivity.form, csInst, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  positivity

/-- **Cauchy–Schwarz for finite sums**, from the positivity method. -/
@[gaimua_req "GM-MCL-001"]
theorem cauchy_schwarz (f g : Fin n → ℝ) : (∑ i, f i * g i) ^ 2 ≤ (∑ i, f i ^ 2) * ∑ i, g i ^ 2 := by
  have h := Positivity.sound (csInst f g) (certified2.2 ⟨cs_form_nonneg f g, rfl⟩)
  simp only [csInst] at h
  nlinarith [h]

/-! ## Amplify: power-bounded matrices and the moment lemma -/

theorem pow_mulVec_eigen {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) (l : ℝ) (hv : A *ᵥ v = l • v) :
    ∀ k : ℕ, (A ^ k) *ᵥ v = l ^ k • v := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

/-- The amplification instance of an eigenvalue `l` of `A` with eigenvector `v`, read on coordinate `j`. -/
noncomputable def eigenInst {m : ℕ} (_A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) (l : ℝ) (j : Fin m) (B : ℝ) :
    Amplify.Inst :=
  ⟨|l|, 1, B / |v j|, fun k => |l| ^ k, fun k => 1 ^ k⟩

theorem eigenInst_c0 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) (l : ℝ) (j : Fin m) (B : ℝ) :
    Amplify.c0 (eigenInst A v l j B) := ⟨fun _ => rfl, abs_nonneg l⟩

theorem eigenInst_c1 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) (l : ℝ) (j : Fin m) (B : ℝ) :
    Amplify.c1 (eigenInst A v l j B) := ⟨fun _ => rfl, zero_le_one⟩

theorem eigenInst_c2 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) (l : ℝ) (j : Fin m) (B : ℝ)
    (hv : A *ᵥ v = l • v) (hj : v j ≠ 0) (hb : ∀ k, |((A ^ k) *ᵥ v) j| ≤ B) : Amplify.c2 (eigenInst A v l j B) := by
  intro k _
  have hpos : 0 < |v j| := abs_pos.2 hj
  have hk := hb k
  rw [pow_mulVec_eigen A v l hv k, Pi.smul_apply, smul_eq_mul, abs_mul, abs_pow] at hk
  show |l| ^ k ≤ B / |v j| * 1 ^ k
  rw [one_pow, mul_one, le_div_iff₀ hpos]
  exact hk

/-- **A power-bounded matrix has its real eigenvalues in `[−1, 1]`**: if one coordinate of the orbit of an
eigenvector stays bounded, the eigenvalue has modulus at most one. -/
@[gaimua_req "GM-MCL-001"]
theorem eigen_le_one {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) (l : ℝ) (j : Fin m) (B : ℝ)
    (hv : A *ᵥ v = l • v) (hj : v j ≠ 0) (hb : ∀ k, |((A ^ k) *ᵥ v) j| ≤ B) : |l| ≤ 1 :=
  Amplify.sound (eigenInst A v l j B)
    (certified3.2 ⟨eigenInst_c0 A v l j B, eigenInst_c1 A v l j B, eigenInst_c2 A v l j B hv hj hb⟩)

/-- The swap of two coordinates. -/
def swap : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem swap_eigen : swap *ᵥ ![1, -1] = (-1 : ℝ) • ![1, -1] := by
  ext i; fin_cases i <;> simp [swap, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem swap_sq : swap ^ 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swap, sq, Matrix.mul_apply, Fin.sum_univ_two]

theorem swap_orbit : ∀ k, |((swap ^ k) *ᵥ ![1, -1]) 0| ≤ 1 := by
  intro k
  rw [pow_mulVec_eigen swap ![1, -1] (-1) swap_eigen k]
  simp [abs_pow]

/-- **The moment lemma (Deligne type).** Nonnegative `α₁, …, α_k` whose power sums satisfy `Σ αᵢⁿ ≤ C βⁿ` for every
`n ≥ 1`, with `C` independent of `n`, are each at most `β`. -/
@[gaimua_req "GM-MCL-001"]
theorem moment_bound {k : ℕ} (α : Fin k → ℝ) (β C : ℝ) (hα : ∀ i, 0 ≤ α i) (hβ : 0 ≤ β)
    (h : ∀ n : ℕ, 1 ≤ n → ∑ i, α i ^ n ≤ C * β ^ n) (i : Fin k) : α i ≤ β :=
  Amplify.sound ⟨α i, β, C, fun n => α i ^ n, fun n => β ^ n⟩
    (certified3.2 ⟨⟨fun _ => rfl, hα i⟩, ⟨fun _ => rfl, hβ⟩, fun n hn =>
      le_trans (Finset.single_le_sum (fun j _ => pow_nonneg (hα j) n) (Finset.mem_univ i)) (h n hn)⟩)

/-! ## Bootstrap: the nested radical and the quadratic bootstrap -/

/-- The improvement map of the nested radical. -/
noncomputable def radical (x : ℝ) : ℝ := Real.sqrt (2 + x)

noncomputable def radicalInst : Bootstrap.DiscInst := ⟨radical, 0, 2⟩

theorem radical_mono : Bootstrap.d0 radicalInst := fun _ _ h => Real.sqrt_le_sqrt (by linarith)
theorem radical_start : Bootstrap.d1 radicalInst := Real.sqrt_nonneg _
theorem radical_continuous : Bootstrap.d3 radicalInst := (continuous_const.add continuous_id).sqrt

theorem radical_ceiling : Bootstrap.d2 radicalInst := by
  refine ⟨show (0 : ℝ) ≤ 2 by norm_num, fun x hx => ?_⟩
  have hx' : x ≤ 2 := hx
  show Real.sqrt (2 + x) ≤ 2
  calc Real.sqrt (2 + x) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = 2 := Real.sqrt_sq (by norm_num)

/-- **The nested radical converges to 2**, from the discrete bootstrap: the limit `L ∈ [0, 2]` satisfies
`√(2 + L) = L`, whose only solution there is `2`. -/
@[gaimua_req "GM-MCL-001"]
theorem nested_radical : Tendsto (fun n => radical^[n] 0) atTop (𝓝 2) := by
  obtain ⟨L, hL, hfix, h0, _⟩ := Bootstrap.discrete_sound radicalInst
    (certified4.2 ⟨radical_mono, radical_start, radical_ceiling, radical_continuous⟩)
  have hfix' : Real.sqrt (2 + L) = L := hfix
  have h0' : (0 : ℝ) ≤ L := h0
  have hsq : L ^ 2 = 2 + L := by
    rw [← hfix', Real.sq_sqrt (by nlinarith [Real.sqrt_nonneg (2 + L)])]
    rw [hfix']
  have hroots : (L - 2) * (L + 1) = 0 := by nlinarith
  have : L = 2 := by
    rcases mul_eq_zero.1 hroots with h | h
    · linarith
    · linarith
  rw [← this]
  exact hL

/-- **The quadratic bootstrap.** A continuous `u` on `[0, 1]` with `u(0) ≤ A` and `u ≤ A + ε u²`, where
`8 ε A ≤ 1`, stays at most `2A`: under the hypothesis `u ≤ 4A`, `ε u² ≤ u/2`, so `u ≤ 2A`. -/
@[gaimua_req "GM-MCL-001"]
theorem quadratic_bootstrap (u : ℝ → ℝ) (A ε : ℝ) (hA : 0 < A) (hε : 0 ≤ ε) (hsmall : 8 * ε * A ≤ 1)
    (hc : ContinuousOn u (Icc 0 1)) (h0 : u 0 ≤ A) (hu : ∀ t ∈ Icc (0 : ℝ) 1, u t ≤ A + ε * u t ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) 1, u t ≤ 2 * A :=
  Bootstrap.continuity_sound ⟨u, 4 * A, 2 * A⟩ (certified3.2 ⟨hc, by show u 0 ≤ 2 * A; linarith, by linarith,
    fun t ht hle => by
      have h1 := hu t ht
      by_cases hneg : u t ≤ 0
      · linarith
      · push Not at hneg
        nlinarith [mul_le_mul_of_nonneg_left hle (mul_nonneg hε hneg.le)]⟩)

/-- The registry's toy instance of the continuity argument: `t ↦ t/2` under the hypothesis `≤ 2`, improved to `≤ 1`. -/
noncomputable def halfInst : Bootstrap.ContInst := ⟨fun t => t / 2, 2, 1⟩

theorem half_k0 : Bootstrap.k0 halfInst := (continuous_id.div_const 2).continuousOn
theorem half_k1 : Bootstrap.k1 halfInst := by norm_num [Bootstrap.k1, halfInst]
theorem half_k2 : Bootstrap.k2 halfInst :=
  ⟨by norm_num [halfInst], fun t ht _ => by simp only [halfInst]; linarith [ht.2]⟩

end GaiMua.Method.Instances
