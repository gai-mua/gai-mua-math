import GaiMua.Research.StandardConjectures.EndWorldFormal

/-!
# The unitary-model metatheorem (M5, plan v6.2 S1.1; layers L1, L4, Topos-MoE)

Every positivity source the engine knows has one shape: the form on a piece `S` of algebraic classes is a positive
combination of squared absolute values,

  `q(x, x) = Σ_k w_k |Φ_k(x)|²`, `w_k > 0`, `Φ(x) = 0 ⇒ x = 0`.

`Φ` is a realization in a Hilbert space where the involution becomes the conjugate transpose. This file turns the
shape into the engine's interface for experts.

* `UModel` — the data: realization `Φ`, weights `w`, the identity `hq`, injectivity `hinj`.
* `unitary_model_pos` — **the metatheorem**: a unitary model makes the form positive definite on `S`.
* Constructors, one for each source and each gluing operation:
  - `ofHermGram` — classes `e_α` with a Hermitian Gram matrix `G_αβ = d Σ_k conj(w_kα) w_kβ`. This covers u1
    (Toeplitz, purity) and u4 (group characters).
  - `ofNonneg` — place-wise nonnegative contributions with positive weights, u2 (CM transfer, Rosati).
  - `glue` — an orthogonal sum of two models (O5).
  - `pullback` — along an injective map that scales the form by a positive constant (descent: finite maps,
    dominant maps).
* Re-derivations through the interface: `twisted_via_model` (JoinPurity), `cm_via_model` (CMTransfer),
  `descent_via_model` (EndDescent).
-/

namespace GaiMua.Research.StandardConjectures.UnitaryModel

open Complex

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- **A unitary model** of the form `q` on the set `S` of classes. -/
structure UModel (q : LinearMap.BilinForm ℚ V) (S : Set V) where
  r : ℕ
  Φ : V → Fin r → ℂ
  w : Fin r → ℝ
  hw : ∀ k, 0 < w k
  hq : ∀ x ∈ S, ((q x x : ℚ) : ℝ) = ∑ k, w k * Complex.normSq (Φ x k)
  hinj : ∀ x ∈ S, Φ x = 0 → x = 0

/-- **The metatheorem.** -/
theorem unitary_model_pos {q : LinearMap.BilinForm ℚ V} {S : Set V} (M : UModel q S) :
    ∀ x ∈ S, x ≠ 0 → 0 < q x x := by
  intro x hx h0
  have hne : M.Φ x ≠ 0 := fun h => h0 (M.hinj x hx h)
  obtain ⟨k, hk⟩ : ∃ k, M.Φ x k ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (funext h)
  have hpos : (0 : ℝ) < ∑ k, M.w k * Complex.normSq (M.Φ x k) := by
    apply lt_of_lt_of_le (mul_pos (M.hw k) (Complex.normSq_pos.mpr hk))
    exact Finset.single_le_sum (f := fun k => M.w k * Complex.normSq (M.Φ x k))
      (fun j _ => mul_nonneg (M.hw j).le (Complex.normSq_nonneg _)) (Finset.mem_univ k)
  have : (0 : ℝ) < ((q x x : ℚ) : ℝ) := by rw [M.hq x hx]; exact hpos
  exact_mod_cast this

/-! ## Gluing and descent -/

/-- **Orthogonal sum of two models (O5).** -/
def glue {q : LinearMap.BilinForm ℚ V} {S S₁ S₂ : Set V} (M₁ : UModel q S₁) (M₂ : UModel q S₂) (p₁ p₂ : V → V)
    (hdec : ∀ x ∈ S, x = p₁ x + p₂ x) (h₁ : ∀ x ∈ S, p₁ x ∈ S₁) (h₂ : ∀ x ∈ S, p₂ x ∈ S₂)
    (horth : ∀ x ∈ S, q (p₁ x) (p₂ x) = 0) (horth' : ∀ x ∈ S, q (p₂ x) (p₁ x) = 0) : UModel q S where
  r := M₁.r + M₂.r
  Φ x := Fin.append (M₁.Φ (p₁ x)) (M₂.Φ (p₂ x))
  w := Fin.append M₁.w M₂.w
  hw k := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa using M₁.hw i
    · simpa using M₂.hw j
  hq x hx := by
    have e : q x x = q (p₁ x) (p₁ x) + q (p₂ x) (p₂ x) := by
      conv_lhs => rw [hdec x hx]
      simp only [map_add, LinearMap.add_apply, horth x hx, horth' x hx]
      ring
    rw [e, Fin.sum_univ_add]
    push_cast
    rw [M₁.hq _ (h₁ x hx), M₂.hq _ (h₂ x hx)]
    simp [Fin.append_left, Fin.append_right]
  hinj x hx h := by
    have a1 : M₁.Φ (p₁ x) = 0 := funext fun i => by
      have := congrFun h (Fin.castAdd M₂.r i)
      simpa using this
    have a2 : M₂.Φ (p₂ x) = 0 := funext fun j => by
      have := congrFun h (Fin.natAdd M₁.r j)
      simpa using this
    rw [hdec x hx, M₁.hinj _ (h₁ x hx) a1, M₂.hinj _ (h₂ x hx) a2, add_zero]

/-- **Pullback (descent)** along an injective map scaling the form by `dg > 0`. -/
noncomputable def pullback {VX : Type*} [AddCommGroup VX] [Module ℚ VX] {qX : LinearMap.BilinForm ℚ VX} {SX : Set VX}
    {q : LinearMap.BilinForm ℚ V} {S : Set V} (M : UModel q S) (f : VX →ₗ[ℚ] V) (dg : ℚ) (hdg : 0 < dg)
    (hf : ∀ x, q (f x) (f x) = dg * qX x x) (hinj : ∀ x, f x = 0 → x = 0) (hS : ∀ x ∈ SX, f x ∈ S) :
    UModel qX SX where
  r := M.r
  Φ x := M.Φ (f x)
  w k := M.w k / dg
  hw k := div_pos (M.hw k) (by exact_mod_cast hdg)
  hq x hx := by
    have h := M.hq _ (hS x hx)
    rw [hf] at h
    push_cast at h
    have hd : (dg : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hdg)
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, ← h]
    field_simp
  hinj x hx h := hinj x (M.hinj _ (hS x hx) h)

/-! ## Sources -/

/-- **Nonnegative place-wise contributions** (u2: CM transfer, Rosati): `q(x, x) = Σ_v δ_v z_v(x)`, `δ_v > 0`,
`z_v ≥ 0`, some `z_v > 0` when `x ≠ 0`. The realization is `Φ_v = √z_v`. -/
noncomputable def ofNonneg (q : LinearMap.BilinForm ℚ V) (S : Set V) (r : ℕ) (δ : Fin r → ℝ) (z : V → Fin r → ℝ)
    (hδ : ∀ v, 0 < δ v) (hz0 : ∀ x ∈ S, ∀ v, 0 ≤ z x v) (hrel : ∀ x ∈ S, ((q x x : ℚ) : ℝ) = ∑ v, δ v * z x v)
    (hpos : ∀ x ∈ S, x ≠ 0 → ∃ v, 0 < z x v) : UModel q S where
  r := r
  Φ x v := ((Real.sqrt (z x v) : ℝ) : ℂ)
  w := δ
  hw := hδ
  hq x hx := by
    rw [hrel x hx]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (hz0 x hx v)]
  hinj x hx h := by
    by_contra h0
    obtain ⟨v, hv⟩ := hpos x hx h0
    have := congrFun h v
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at this
    rw [Real.sqrt_eq_zero (hz0 x hx v)] at this
    exact absurd this hv.ne'

/-- The coefficients of a class in the span of `e`. -/
noncomputable def coef {ι : Type*} [Fintype ι] (e : ι → V) (x : V) (h : x ∈ Submodule.span ℚ (Set.range e)) :
    ι → ℚ :=
  Classical.choose ((Submodule.mem_span_range_iff_exists_fun ℚ).mp h)

theorem coef_spec {ι : Type*} [Fintype ι] (e : ι → V) (x : V) (h : x ∈ Submodule.span ℚ (Set.range e)) :
    ∑ a, coef e x h a • e a = x :=
  Classical.choose_spec ((Submodule.mem_span_range_iff_exists_fun ℚ).mp h)

/-- The Hermitian identity: `Σ_{a,b} c_a c_b G_ab = d Σ_k |Σ_a c_a w_ka|²`. -/
theorem herm_identity {ι : Type*} [Fintype ι] {r : ℕ} (G : ι → ι → ℚ) (d : ℚ) (w : Fin r → ι → ℂ)
    (hG : ∀ a b, (G a b : ℂ) = (d : ℂ) * ∑ k, starRingEnd ℂ (w k a) * w k b) (c : ι → ℚ) :
    ((∑ a, ∑ b, c a * c b * G a b : ℚ) : ℝ) =
      (d : ℝ) * ∑ k, Complex.normSq (∑ a, (c a : ℂ) * w k a) := by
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
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_ratCast, Complex.ofReal_ratCast, key]

/-- **Hermitian Gram classes** (u1 Toeplitz / purity, u4 group characters). -/
noncomputable def ofHermGram {ι : Type*} [Fintype ι] {r : ℕ} (q : LinearMap.BilinForm ℚ V) (e : ι → V)
    (G : ι → ι → ℚ) (d : ℚ) (hd : 0 < d) (w : Fin r → ι → ℂ) (hqe : ∀ a b, q (e a) (e b) = G a b)
    (hG : ∀ a b, (G a b : ℂ) = (d : ℂ) * ∑ k, starRingEnd ℂ (w k a) * w k b)
    (hnd : ∀ y ∈ Submodule.span ℚ (Set.range e), y ≠ 0 → ∃ b, q y (e b) ≠ 0) :
    UModel q (Submodule.span ℚ (Set.range e) : Set V) where
  r := r
  Φ x := by
    classical
    exact if h : x ∈ Submodule.span ℚ (Set.range e) then fun k => ∑ a, (coef e x h a : ℂ) * w k a else 0
  w _ := d
  hw _ := by exact_mod_cast hd
  hq x hx := by
    have hx' : x ∈ Submodule.span ℚ (Set.range e) := hx
    simp only [dite_eq_ite, hx', dif_pos]
    set c := coef e x hx'
    have hqq : q x x = ∑ a, ∑ b, c a * c b * G a b := by
      have hlin : ∀ b, q x (e b) = ∑ a, c a * G a b := by
        intro b
        conv_lhs => rw [← coef_spec e x hx']
        simp [map_sum, LinearMap.sum_apply, map_smul, hqe]
        rfl
      calc q x x = q x (∑ b, c b • e b) := by rw [coef_spec e x hx']
        _ = ∑ b, c b * q x (e b) := by simp [map_sum, map_smul]
        _ = ∑ b, c b * ∑ a, c a * G a b := by simp_rw [hlin]
        _ = ∑ a, ∑ b, c a * c b * G a b := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hqq, herm_identity G d w hG c, Finset.mul_sum]
  hinj x hx h := by
    have hx' : x ∈ Submodule.span ℚ (Set.range e) := hx
    simp only [hx', dif_pos] at h
    set c := coef e x hx'
    by_contra h0
    obtain ⟨b, hb⟩ := hnd x hx' h0
    have hfz : ∀ k, ∑ a, (c a : ℂ) * w k a = 0 := fun k => congrFun h k
    have hsum : ∑ a, ∑ b, c a * c b * G a b = 0 := by
      have := herm_identity G d w hG c
      simp only [hfz, map_zero, Finset.sum_const_zero, mul_zero] at this
      exact_mod_cast this
    have hrad := (JoinPurity.herm_gram G d hd w hG c).2 hsum b
    apply hb
    conv_lhs => rw [← coef_spec e x hx']
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hqe]
    exact hrad

/-! ## Re-derivations through the interface (S1.1 acceptance) -/

/-- `JoinPurity.twisted_purity_hodge`, through the interface. -/
theorem twisted_via_model (q : LinearMap.BilinForm ℚ V) {ι : Type*} [Fintype ι] {r : ℕ} (e : ι → V)
    (G : ι → ι → ℚ) (d : ℚ) (hd : 0 < d) (lam : Fin r → ℂ) (chi : Fin r → ι → ℂ) (ex : ι → ℕ)
    (hu : ∀ k, ‖lam k‖ = 1) (hchi : ∀ k a, ‖chi k a‖ = 1) (hq : ∀ a b, q (e a) (e b) = G a b)
    (hG : ∀ a b, (G a b : ℂ) = (d : ℂ) * ∑ k, (chi k a)⁻¹ * chi k b * lam k ^ (((ex b : ℕ) : ℤ) - ((ex a : ℕ) : ℤ)))
    (hnd : ∀ y ∈ Submodule.span ℚ (Set.range e), y ≠ 0 → ∃ b, q y (e b) ≠ 0) :
    ∀ y ∈ Submodule.span ℚ (Set.range e), y ≠ 0 → 0 < q y y := by
  have hinv : ∀ z : ℂ, ‖z‖ = 1 → z⁻¹ = starRingEnd ℂ z := by
    intro z hz
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
    simp
  have hG' : ∀ a b, (G a b : ℂ) = (d : ℂ) * ∑ k, starRingEnd ℂ (chi k a * lam k ^ ex a) * (chi k b * lam k ^ ex b) := by
    intro a b
    rw [hG]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PurityToeplitz.zpow_unit _ (hu k), hinv _ (hchi k a)]
    simp only [map_mul, map_pow]
    ring
  exact unitary_model_pos (ofHermGram q e G d hd (fun k a => chi k a * lam k ^ ex a) hq hG' hnd)

/-- `CMTransfer.cm_transfer`, through the interface. -/
theorem cm_via_model (q : LinearMap.BilinForm ℚ V) (S : Set V) (r : ℕ) (δ : Fin r → ℝ) (z : V → Fin r → ℝ)
    (hδ : ∀ v, 0 < δ v) (hrel : ∀ x ∈ S, ((q x x : ℚ) : ℝ) = ∑ v, δ v * z x v)
    (hz : ∀ x ∈ S, x ≠ 0 → (∀ v, 0 ≤ z x v) ∧ ∃ v, 0 < z x v) (hz0 : ∀ v, 0 ≤ z 0 v) :
    ∀ x ∈ S, x ≠ 0 → 0 < q x x := by
  classical
  have hnn : ∀ x ∈ S, ∀ v, 0 ≤ z x v := fun x hx v => by
    by_cases h : x = 0
    · subst h; exact hz0 v
    · exact (hz x hx h).1 v
  exact unitary_model_pos (ofNonneg q S r δ z hδ hnn hrel fun x hx h => (hz x hx h).2)

/-- `EndDescent.finite_descent`, through the interface. -/
theorem descent_via_model {VX : Type*} [AddCommGroup VX] [Module ℚ VX] (qX : LinearMap.BilinForm ℚ VX)
    (q : LinearMap.BilinForm ℚ V) (S : Set V) (M : UModel q S) (f : VX →ₗ[ℚ] V) (dg : ℚ) (hdg : 0 < dg)
    (hf : ∀ x, q (f x) (f x) = dg * qX x x) (hinj : ∀ x, f x = 0 → x = 0) (P : Set VX)
    (hP : ∀ x ∈ P, f x ∈ S) : ∀ x ∈ P, x ≠ 0 → 0 < qX x x :=
  unitary_model_pos (pullback M f dg hdg hf hinj hP)

/-- **Nonempty instance (G-NONVACUOUS)**: one class with `G = 2 = 2·|1|²`. -/
theorem umodel_nonvacuous :
    ∀ y ∈ Submodule.span ℚ (Set.range ![(1 : ℚ)]), y ≠ 0 → 0 < ((2 : ℚ) • LinearMap.mul ℚ ℚ) y y :=
  unitary_model_pos (ofHermGram ((2 : ℚ) • LinearMap.mul ℚ ℚ) ![1] (fun _ _ => 2) 2 (by norm_num)
    (r := 1) (fun _ _ => 1) (fun a b => by fin_cases a; fin_cases b; simp)
    (fun a b => by fin_cases a; fin_cases b; simp) (fun y _ hy => ⟨0, by simp [hy]⟩))

end GaiMua.Research.StandardConjectures.UnitaryModel
