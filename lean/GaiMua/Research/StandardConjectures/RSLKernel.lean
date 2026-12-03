import GaiMua.Research.StandardConjectures.ShimuraW8H

/-!
# The kernel judgments of the Rising-Sea Loop (M5, plan v13.1, J1–J2)

These theorems are the soundness statements behind the new layer judgments. Through the kernel's `check` service
they are the judgments.

* **L2 `selfadjoint_orth`** — eigenvectors of a self-adjoint correspondence with distinct eigenvalues are orthogonal.
  This is the vanishing of the couplings between isotypic blocks.
* **L4 `pd_of_psd_det`** — a positive semidefinite symmetric real matrix with nonzero determinant is positive definite.
* **L4 / L3 `chamber_pos`** — **the chamber principle.** A continuous family of symmetric real matrices on a connected
  space, with nonvanishing determinant everywhere and positive definite at one point, is positive definite everywhere.
  For Satake parameters: the regular part of the compact torus is a chamber of the determinant divisor. There,
  positivity at one point propagates to all tempered generic parameters.
* **L4 `gram_complete`** — **Gram completeness (GCD).** Suppose the classes `z_a` have the intersection matrix of
  linearly independent vectors `w_a` of an inner product space, and their number is `dim V`. Then they span `V`,
  giving the Tate conjecture for the block, and the form is positive definite on `V`, giving the Hodge-type sign.
  One computation decides both.
* **`cep`** — **the correspondence-enlargement principle.** Suppose the classes split orthogonally into lifted blocks
  (positive by Hodge–Riemann on the lift) and blocks with a positive-definite witness: a UGP / Gram realization, a
  TL / SO / unitary block, or a local-data sign. Then the form is positive.
* `tl_all_g` — the chamber principle on `(−2, 2)`: the periodic Temperley–Lieb Gram matrices of every size, given the
  Tian–Xiao determinant `±(T² − 4)^t` and positivity at one point.
-/

namespace GaiMua.Research.StandardConjectures.RSLKernel

open Matrix ShimuraW8 ShimuraW8H

/-- **L2: self-adjoint orthogonality.** -/
theorem selfadjoint_orth {V : Type*} [AddCommGroup V] [Module ℝ V] (q : LinearMap.BilinForm ℝ V)
    (T : V →ₗ[ℝ] V) (hadj : ∀ x y, q (T x) y = q x (T y)) {x y : V} {a b : ℝ}
    (hx : T x = a • x) (hy : T y = b • y) (hab : a ≠ b) : q x y = 0 := by
  have h1 : q (T x) y = a * q x y := by rw [hx]; simp
  have h2 : q x (T y) = b * q x y := by rw [hy]; simp
  have : (a - b) * q x y = 0 := by rw [sub_mul, ← h1, ← h2, hadj, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hab)

/-- The quadratic form of a matrix. -/
def qf {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x : n → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ x)

theorem qf_symm {n : Type*} [Fintype n] (M : Matrix n n ℝ) (hs : M.IsSymm) (x y : n → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, dotProduct_comm]

theorem qf_add_smul {n : Type*} [Fintype n] (M : Matrix n n ℝ) (hs : M.IsSymm) (x y : n → ℝ) (t : ℝ) :
    qf M (x + t • y) = qf M x + 2 * t * (y ⬝ᵥ (M *ᵥ x)) + t ^ 2 * qf M y := by
  unfold qf
  rw [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, qf_symm M hs x y]
  simp only [smul_eq_mul]
  ring

/-- **L4: positive semidefinite with nonzero determinant is positive definite.** -/
theorem pd_of_psd_det {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (hs : M.IsSymm)
    (hpsd : ∀ x, 0 ≤ qf M x) (hdet : M.det ≠ 0) : ∀ x, x ≠ 0 → 0 < qf M x := by
  intro x hx
  rcases (hpsd x).lt_or_eq with h | h
  · exact h
  · exfalso
    have hkey : ∀ y, y ⬝ᵥ (M *ᵥ x) = 0 := by
      intro y
      set b := y ⬝ᵥ (M *ᵥ x)
      set c := qf M y
      have hc : 0 ≤ c := hpsd y
      by_contra hb
      have := hpsd (x + (-b / (c + 1)) • y)
      rw [qf_add_smul M hs, ← h] at this
      have hc1 : 0 < c + 1 := by linarith
      have hb2 : 0 < b ^ 2 := by positivity
      have e : 0 + 2 * (-b / (c + 1)) * b + (-b / (c + 1)) ^ 2 * c = -b ^ 2 * (c + 2) / (c + 1) ^ 2 := by
        field_simp
        ring
      rw [e] at this
      have : -b ^ 2 * (c + 2) / (c + 1) ^ 2 < 0 := by
        apply div_neg_of_neg_of_pos
        · nlinarith
        · positivity
      linarith
    have hMx : M *ᵥ x = 0 := by
      have := hkey (M *ᵥ x)
      exact dotProduct_self_eq_zero.mp this
    exact hdet ((exists_mulVec_eq_zero_iff).mp ⟨x, hx, hMx⟩)

theorem qf_continuous {K : Type*} [TopologicalSpace K] {n : Type*} [Fintype n] (M : K → Matrix n n ℝ)
    (hM : ∀ i j, Continuous fun k => M k i j) (x : n → ℝ) : Continuous fun k => qf (M k) x := by
  unfold qf
  simp only [dotProduct, mulVec]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    (continuous_finsetSum _ fun j _ => (hM i j).mul continuous_const)

theorem qf_smul {n : Type*} [Fintype n] (M : Matrix n n ℝ) (r : ℝ) (x : n → ℝ) :
    qf M (r • x) = r ^ 2 * qf M x := by
  unfold qf
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul]
  ring

/-- **The chamber principle.** -/
theorem chamber_pos {K : Type*} [TopologicalSpace K] [ConnectedSpace K] {n : Type*} [Fintype n]
    [DecidableEq n] (M : K → Matrix n n ℝ) (hM : ∀ i j, Continuous fun k => M k i j) (hs : ∀ k, (M k).IsSymm)
    (hdet : ∀ k, (M k).det ≠ 0) (k0 : K) (h0 : ∀ x, x ≠ 0 → 0 < qf (M k0) x) :
    ∀ k x, x ≠ 0 → 0 < qf (M k) x := by
  set U : Set K := {k | ∀ x, x ≠ 0 → 0 < qf (M k) x} with hU
  -- closed
  have hclosed : IsClosed U := by
    have hsub : closure U ⊆ U := by
      intro k hk
      have hpsd : ∀ x, 0 ≤ qf (M k) x := by
        intro x
        have hC : IsClosed {k : K | 0 ≤ qf (M k) x} := isClosed_le continuous_const (qf_continuous M hM x)
        have hUs : U ⊆ {k : K | 0 ≤ qf (M k) x} := by
          intro k' hk'
          by_cases hx : x = 0
          · simp [hx, qf]
          · exact (hk' x hx).le
        exact closure_minimal hUs hC hk
      exact pd_of_psd_det (M k) (hs k) hpsd (hdet k)
    exact closure_subset_iff_isClosed.mp hsub
  -- open
  have hopen : IsOpen U := by
    rw [isOpen_iff_forall_mem_open]
    intro k1 hk1
    by_cases hn : IsEmpty n
    · refine ⟨Set.univ, fun k _ x hx => absurd (funext fun i => (hn.false i).elim) hx, isOpen_univ, trivial⟩
    · rw [not_isEmpty_iff] at hn
      set S := Metric.sphere (0 : n → ℝ) 1
      have hSc : IsCompact S := isCompact_sphere 0 1
      have hSne : S.Nonempty := ⟨fun _ => 1, by simp [S]⟩
      have hcont1 : ContinuousOn (fun x => qf (M k1) x) S := by
        unfold qf
        exact (Continuous.continuousOn (by fun_prop))
      obtain ⟨x0, hx0S, hmin⟩ := hSc.exists_isMinOn hSne hcont1
      have hx0 : x0 ≠ 0 := by
        intro h
        have : ‖x0‖ = 1 := by simpa [S] using hx0S
        rw [h, norm_zero] at this
        exact zero_ne_one this
      set c := qf (M k1) x0
      have hc : 0 < c := hk1 x0 hx0
      set D : K → ℝ := fun k => ∑ i, ∑ j, |M k i j - M k1 i j|
      have hD : Continuous D := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((hM i j).sub continuous_const).abs
      refine ⟨{k | D k < c / 2}, ?_, isOpen_lt hD continuous_const, ?_⟩
      · intro k hk x hx
        set u := ‖x‖⁻¹ • x
        have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        have hu : ‖u‖ = 1 := by
          simp only [u, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ hxn
        have huS : u ∈ S := by simp [S, hu]
        have hdiff : |qf (M k) u - qf (M k1) u| ≤ D k := by
          have e : qf (M k) u - qf (M k1) u = ∑ i, ∑ j, u i * (M k i j - M k1 i j) * u j := by
            unfold qf
            simp only [dotProduct, mulVec, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
          rw [e]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          have hi : |u i| ≤ 1 := by
            have := norm_le_pi_norm u i
            rw [hu, Real.norm_eq_abs] at this
            exact this
          have hj : |u j| ≤ 1 := by
            have := norm_le_pi_norm u j
            rw [hu, Real.norm_eq_abs] at this
            exact this
          rw [abs_mul, abs_mul]
          have h0i : 0 ≤ |u i| := abs_nonneg _
          have h0j : 0 ≤ |u j| := abs_nonneg _
          have h0d : 0 ≤ |M k i j - M k1 i j| := abs_nonneg _
          calc |u i| * |M k i j - M k1 i j| * |u j| ≤ 1 * |M k i j - M k1 i j| * 1 := by
                gcongr
            _ = |M k i j - M k1 i j| := by ring
        have hlow : c ≤ qf (M k1) u := hmin huS
        have hku : 0 < qf (M k) u := by
          have := (abs_le.mp hdiff).1
          have hk' : D k < c / 2 := hk
          linarith
        have hxu : x = ‖x‖ • u := by
          simp only [u, smul_smul, mul_inv_cancel₀ hxn, one_smul]
        rw [hxu, qf_smul]
        have : 0 < ‖x‖ ^ 2 := by positivity
        positivity
      · show D k1 < c / 2
        have : D k1 = 0 := by simp [D]
        rw [this]
        linarith
  have hcl : IsClopen U := ⟨hclosed, hopen⟩
  have huniv := hcl.eq_univ ⟨k0, h0⟩
  intro k x hx
  have : k ∈ U := by rw [huniv]; trivial
  exact this x hx

/-- **The chamber principle on `(−2, 2)`** (periodic Temperley–Lieb Gram matrices of every size): with the Tian–Xiao
determinant nonvanishing on `T² < 4` and positivity at one point, positivity holds for every tempered generic `T`. -/
theorem tl_all_g {n : Type*} [Fintype n] [DecidableEq n] (G : ℝ → Matrix n n ℝ)
    (hG : ∀ i j, Continuous fun t => G t i j) (hs : ∀ t, (G t).IsSymm)
    (hdet : ∀ t ∈ Set.Ioo (-2 : ℝ) 2, (G t).det ≠ 0) (t0 : ℝ) (ht0 : t0 ∈ Set.Ioo (-2 : ℝ) 2)
    (h0 : ∀ x, x ≠ 0 → 0 < qf (G t0) x) : ∀ t ∈ Set.Ioo (-2 : ℝ) 2, ∀ x, x ≠ 0 → 0 < qf (G t) x := by
  have : ConnectedSpace (Set.Ioo (-2 : ℝ) 2) := isConnected_iff_connectedSpace.mp (isConnected_Ioo (by norm_num))
  intro t ht x hx
  exact chamber_pos (K := Set.Ioo (-2 : ℝ) 2) (fun s => G s) (fun i j => (hG i j).comp continuous_subtype_val)
    (fun s => hs s) (fun s => hdet s s.2) ⟨t0, ht0⟩ h0 ⟨t, ht⟩ x hx

/-- **Gram completeness (GCD): Tate and Hodge type from one computation.** -/
theorem gram_complete {ι V E : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q : LinearMap.BilinForm ℝ V) (z : ι → V) (w : ι → E)
    (hG : ∀ a b, q (z a) (z b) = inner ℝ (w a) (w b)) (hind : LinearIndependent ℝ w)
    (hcard : Fintype.card ι = Module.finrank ℝ V) :
    Submodule.span ℝ (Set.range z) = ⊤ ∧ ∀ v : V, v ≠ 0 → 0 < q v v := by
  have hlin : ∀ c : ι → ℝ, q (∑ a, c a • z a) (∑ a, c a • z a) = inner ℝ (∑ a, c a • w a) (∑ a, c a • w a) := by
    intro c
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, hG]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  have hzind : LinearIndependent ℝ z := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : inner ℝ (∑ a, c a • w a) (∑ a, c a • w a) = (0 : ℝ) := by rw [← hlin, hc]; simp
    have hw : ∑ a, c a • w a = 0 := inner_self_eq_zero.mp h0
    exact (Fintype.linearIndependent_iff.mp hind) c hw
  have hspan := hzind.span_eq_top_of_card_eq_finrank' hcard
  refine ⟨hspan, fun v hv => ?_⟩
  have hv' : v ∈ Submodule.span ℝ (Set.range z) := by rw [hspan]; trivial
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv'
  rw [hlin]
  apply real_inner_self_pos.mpr
  intro h
  apply hv
  have : ∀ a, c a = 0 := (Fintype.linearIndependent_iff.mp hind) c h
  simp [this]

/-- **The correspondence-enlargement principle (CEP).** Every non-lifted block carries a positive-definite witness
(UGP / Gram, TL, SO, unitary, or local data, all expressed as `IsPDBlock`). -/
theorem cep {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    (q : LinearMap.BilinForm ℝ V) (S : Set V) (p : ι → V → V) (amb : ι → Prop)
    (hdec : ∀ x ∈ S, x = ∑ i, p i x) (horth : ∀ x ∈ S, ∀ i j, i ≠ j → q (p i x) (p j x) = 0)
    (hamb : ∀ x ∈ S, ∀ i, amb i → p i x ≠ 0 → 0 < q (p i x) (p i x))
    (hwit : ∀ i, ¬ amb i → IsPDBlock q (p i '' S) ∨ (∀ y ∈ p i '' S, y ≠ 0 → 0 < q y y)) :
    ∀ x ∈ S, x ≠ 0 → 0 < q x x :=
  block_pos_real q S p hdec horth fun x hx i h => by
    by_cases ha : amb i
    · exact hamb x hx i ha h
    · rcases hwit i ha with hB | hL
      · exact pdBlock_pos q _ hB _ ⟨x, hx, rfl⟩ h
      · exact hL _ ⟨x, hx, rfl⟩ h

/-- **G-NONVACUOUS** for the chamber principle: the constant family `1` on a one-point space. -/
theorem chamber_nonvacuous : ∀ (k : Unit) (x : Fin 1 → ℝ), x ≠ 0 → 0 < qf ((fun _ : Unit => (1 : Matrix (Fin 1) (Fin 1) ℝ)) k) x := by
  refine chamber_pos (fun _ => 1) (fun i j => continuous_const) (fun _ => isSymm_one) (fun _ => by simp) () ?_
  intro x hx
  have : x 0 ≠ 0 := fun h => hx (funext fun i => by fin_cases i; exact h)
  simp [qf, dotProduct]
  positivity

end GaiMua.Research.StandardConjectures.RSLKernel
