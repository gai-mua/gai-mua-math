import GaiMua.Research.StandardConjectures.Kleiman
import Mathlib.Algebra.DualNumber

/-!
# Concrete models for the statement tests of M5-0

* `P1` — the world of `ℙ¹` over `ℚ` (`d = 1`): `H = ℚ²` with `H² = ℚ e₀`, `H⁰ = ℚ e₁`, the standard triple, and
  every operator algebraic (`H* ≅ A*`). B holds (`P1_B`), in the form of Charles–Markman (`P1_Bdeg0`), and C follows.
* `P1lean` — the same cohomology with only the polynomials in `L` declared algebraic: B fails (`P1lean_not_B`). The
  statement can be false.
* `S` — the numerical ring of `ℙ¹ × ℙ¹`: `ℚ[x, y]/(x², y²)`, `L = x + y`, `deg(xy) = 1`, realized as the dual
  numbers over the dual numbers. The Hodge-type conjecture in codimension 1 holds (`S_hodge1`: the primitive classes
  are `c(x − y)`, with `q = 2c²`).
* `Sneg` — the same ring with the degree map reversed: the Hodge-type statement fails (`Sneg_not_hodge1`).
-/

set_option linter.unusedSectionVars false

namespace GaiMua.Research.StandardConjectures

attribute [local instance] LieRing.ofAssociativeRing

/-! ## The world of `ℙ¹` -/

theorem sh_e0 : sh (Pi.single 0 1) = (1 : ℚ) • (Pi.single 0 1 : Fin 2 → ℚ) := by
  funext k; fin_cases k <;> simp [sh, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem sh_e1 : sh (Pi.single 1 1) = (-1 : ℚ) • (Pi.single 1 1 : Fin 2 → ℚ) := by
  funext k; fin_cases k <;> simp [sh, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem P1_graded : ∀ v : Fin 2 → ℚ,
    v ∈ ⨆ i ∈ Finset.range (2 * 1 + 1), Module.End.eigenspace sh ((i : ℚ) - (1 : ℕ)) := by
  intro v
  have hv : v = v 0 • (Pi.single 0 1 : Fin 2 → ℚ) + v 1 • (Pi.single 1 1 : Fin 2 → ℚ) := by
    funext k; fin_cases k <;> simp
  rw [hv]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · refine Submodule.mem_iSup_of_mem 2 (Submodule.mem_iSup_of_mem (by simp) ?_)
    rw [Module.End.mem_eigenspace_iff, sh_e0]; norm_num
  · refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp) ?_)
    rw [Module.End.mem_eigenspace_iff, sh_e1]; norm_num

theorem sh_apply (v : Fin 2 → ℚ) : sh v = ![v 0, -v 1] := by
  funext k; fin_cases k <;> simp [sh, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem se_apply (v : Fin 2 → ℚ) : se v = ![v 1, 0] := by
  funext k; fin_cases k <;> simp [se, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem sf_apply (v : Fin 2 → ℚ) : sf v = ![0, v 0] := by
  funext k; fin_cases k <;> simp [sf, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The world of `ℙ¹` with every operator algebraic. -/
noncomputable abbrev P1 : LWorld ℚ where
  H := Fin 2 → ℚ
  d := 1
  h := sh
  L := se
  Λ := sf
  triple := std_triple
  graded := P1_graded
  Alg := ⊤
  L_alg := Algebra.mem_top

theorem P1_B : P1.B := Algebra.mem_top

theorem P1_C : P1.Ckun := P1.B_imp_C P1_B

/-- `H²` of `ℙ¹` is the first coordinate axis, `H⁰` the second. -/
theorem P1_H2 (y : Fin 2 → ℚ) (hy : y ∈ P1.Hdeg 2) : y 1 = 0 := by
  have hy' : sh y = ((2 : ℕ) - (1 : ℕ) : ℚ) • y := Module.End.mem_eigenspace_iff.mp hy
  have := congrFun hy' 1
  rw [sh_apply] at this
  simp at this
  linarith

theorem P1_H0 (x : Fin 2 → ℚ) (hx : x ∈ P1.Hdeg 0) : x 0 = 0 := by
  have hx' : sh x = ((0 : ℕ) - (1 : ℕ) : ℚ) • x := Module.End.mem_eigenspace_iff.mp hx
  have := congrFun hx' 0
  rw [sh_apply] at this
  simp at this
  linarith

/-- **B in the form of Charles–Markman, degree 0, on `ℙ¹`**: `Λ` inverts `L : H⁰ → H²`. -/
theorem P1_Bdeg0 : P1.Bdeg 0 := by
  refine ⟨by decide, sf, Algebra.mem_top, ?_, ?_, ?_⟩
  · intro y hy
    have h1 := P1_H2 y hy
    show sf y ∈ Module.End.eigenspace sh ((0 : ℕ) - (1 : ℕ) : ℚ)
    rw [Module.End.mem_eigenspace_iff, sf_apply, sh_apply]
    funext k; fin_cases k <;> simp
  · intro x hx
    have h0 := P1_H0 x hx
    show sf ((se ^ 1) x) = x
    rw [pow_one, se_apply, sf_apply]
    funext k; fin_cases k <;> simp [h0]
  · intro y hy
    have h1 := P1_H2 y hy
    show (se ^ 1) (sf y) = y
    rw [pow_one, sf_apply, se_apply]
    funext k; fin_cases k <;> simp [h1]

/-- The world of `ℙ¹` with only the polynomials in `L` declared algebraic. -/
noncomputable abbrev P1lean : LWorld ℚ :=
  { P1 with Alg := Algebra.adjoin ℚ {se}, L_alg := Algebra.subset_adjoin rfl }

theorem se_sf_ne : se * sf ≠ sf * se := by
  intro h
  have := congrFun (LinearMap.congr_fun h (Pi.single 0 1)) 0
  simp [se, sf, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this

/-- **B can fail**: with only the polynomials in `L` algebraic, `Λ` is not algebraic. -/
theorem P1lean_not_B : ¬ P1lean.B := by
  intro hB
  have hle : Algebra.adjoin ℚ {se} ≤ Subalgebra.centralizer ℚ {se} :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Subalgebra.mem_centralizer_iff ℚ |>.mpr
      (fun g hg => by rw [Set.mem_singleton_iff.mp hg])))
  have hc := (Subalgebra.mem_centralizer_iff ℚ).mp (hle hB) se rfl
  exact se_sf_ne hc

/-! ## The numerical ring of `ℙ¹ × ℙ¹` -/

/-- `ℚ[x, y]/(x², y²)` as the dual numbers over the dual numbers. -/
abbrev SA := DualNumber (DualNumber ℚ)

instance : Module.Finite ℚ (DualNumber ℚ) := inferInstanceAs (Module.Finite ℚ (ℚ × ℚ))
instance : Module.Finite ℚ SA := inferInstanceAs (Module.Finite ℚ (DualNumber ℚ × DualNumber ℚ))

/-- The element `p + q x + r y + s xy`. -/
def mk (p q r s : ℚ) : SA := ⟨⟨p, q⟩, ⟨r, s⟩⟩

def cp (a : SA) : ℚ := a.fst.fst
def cq (a : SA) : ℚ := a.fst.snd
def cr (a : SA) : ℚ := a.snd.fst
def cs (a : SA) : ℚ := a.snd.snd

theorem ext4 {a b : SA} (h1 : cp a = cp b) (h2 : cq a = cq b) (h3 : cr a = cr b) (h4 : cs a = cs b) : a = b :=
  TrivSqZeroExt.ext (TrivSqZeroExt.ext h1 h2) (TrivSqZeroExt.ext h3 h4)

@[simp] theorem cp_mul (a b : SA) : cp (a * b) = cp a * cp b := by
  simp [cp, TrivSqZeroExt.fst_mul]

@[simp] theorem cq_mul (a b : SA) : cq (a * b) = cp a * cq b + cq a * cp b := by
  simp [cp, cq, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]; try ring

@[simp] theorem cr_mul (a b : SA) : cr (a * b) = cp a * cr b + cr a * cp b := by
  simp [cp, cr, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]; try ring

@[simp] theorem cs_mul (a b : SA) : cs (a * b) = cp a * cs b + cs a * cp b + cq a * cr b + cr a * cq b := by
  simp [cp, cq, cr, cs, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]; try ring

@[simp] theorem cp_add (a b : SA) : cp (a + b) = cp a + cp b := rfl
@[simp] theorem cq_add (a b : SA) : cq (a + b) = cq a + cq b := rfl
@[simp] theorem cr_add (a b : SA) : cr (a + b) = cr a + cr b := rfl
@[simp] theorem cs_add (a b : SA) : cs (a + b) = cs a + cs b := rfl
@[simp] theorem cp_smul (c : ℚ) (a : SA) : cp (c • a) = c * cp a := by simp [cp]
@[simp] theorem cq_smul (c : ℚ) (a : SA) : cq (c • a) = c * cq a := by simp [cq]
@[simp] theorem cr_smul (c : ℚ) (a : SA) : cr (c • a) = c * cr a := by simp [cr]
@[simp] theorem cs_smul (c : ℚ) (a : SA) : cs (c • a) = c * cs a := by simp [cs]
@[simp] theorem cp_zero : cp 0 = 0 := rfl
@[simp] theorem cq_zero : cq 0 = 0 := rfl
@[simp] theorem cr_zero : cr 0 = 0 := rfl
@[simp] theorem cs_zero : cs 0 = 0 := rfl
@[simp] theorem cp_one : cp 1 = 1 := rfl
@[simp] theorem cq_one : cq 1 = 0 := rfl
@[simp] theorem cr_one : cr 1 = 0 := rfl
@[simp] theorem cs_one : cs 1 = 0 := rfl
@[simp] theorem cp_mk (p q r s : ℚ) : cp (mk p q r s) = p := rfl
@[simp] theorem cq_mk (p q r s : ℚ) : cq (mk p q r s) = q := rfl
@[simp] theorem cr_mk (p q r s : ℚ) : cr (mk p q r s) = r := rfl
@[simp] theorem cs_mk (p q r s : ℚ) : cs (mk p q r s) = s := rfl

/-- The codimension-`k` part: degree 0 is `ℚ`, degree 1 is `ℚx + ℚy`, degree 2 is `ℚxy`. -/
def sgr (k : ℕ) : Submodule ℚ SA where
  carrier := {a | (k ≠ 0 → cp a = 0) ∧ (k ≠ 1 → cq a = 0 ∧ cr a = 0) ∧ (k ≠ 2 → cs a = 0)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simp [ha.1 h, hb.1 h]
    · simp [(ha.2.1 h).1, (hb.2.1 h).1, (ha.2.1 h).2, (hb.2.1 h).2]
    · simp [ha.2.2 h, hb.2.2 h]
  smul_mem' := by
    intro c a ha
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simp [ha.1 h]
    · simp [(ha.2.1 h).1, (ha.2.1 h).2]
    · simp [ha.2.2 h]

theorem mem_sgr {k : ℕ} {a : SA} :
    a ∈ sgr k ↔ (k ≠ 0 → cp a = 0) ∧ (k ≠ 1 → cq a = 0 ∧ cr a = 0) ∧ (k ≠ 2 → cs a = 0) := Iff.rfl

theorem sgr_mul (i j : ℕ) (a b : SA) (ha : a ∈ sgr i) (hb : b ∈ sgr j) : a * b ∈ sgr (i + j) := by
  rw [mem_sgr] at ha hb ⊢
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, forall_const, one_ne_zero,
      Nat.add_eq_zero_iff, and_false, false_and, not_true_eq_false, IsEmpty.forall_iff] at a1 a2 a3 b1 b2 b3 ⊢ <;>
    simp_all <;> omega

/-- The degree map: the coefficient of `xy`. -/
def sdeg : SA →ₗ[ℚ] ℚ where
  toFun := cs
  map_add' := cs_add
  map_smul' := cs_smul

/-- The numerical ring of `ℙ¹ × ℙ¹` with a chosen degree map (`deg(xy) = σ`). -/
noncomputable abbrev Sring (σ : ℚ) (hσ : σ ≠ 0) : NRing where
  A := SA
  d := 2
  gr := sgr
  one_gr := by rw [mem_sgr]; simp
  mul_gr := sgr_mul
  top := by
    intro k hk
    ext a
    simp only [Submodule.mem_bot]
    constructor
    · intro ha
      rw [mem_sgr] at ha
      exact ext4 (ha.1 (by omega)) (ha.2.1 (by omega)).1 (ha.2.1 (by omega)).2 (ha.2.2 (by omega))
    · rintro rfl; exact (sgr k).zero_mem
  deg := σ • sdeg
  deg_gr := by
    intro k a ha hk
    simp [sdeg, (mem_sgr.mp ha).2.2 hk]
  L := mk 0 1 1 0
  L_gr := by rw [mem_sgr]; simp
  num := by
    intro k hk a ha hdeg
    rw [mem_sgr] at ha
    have hd : ∀ b ∈ sgr (2 - k), σ * cs (a * b) = 0 := fun b hb => by simpa [sdeg] using hdeg b hb
    interval_cases k
    · have := hd (mk 0 0 0 1) (by rw [mem_sgr]; simp)
      simp at this
      exact ext4 (by simp [this.resolve_left hσ]) (by simp [(ha.2.1 (by decide)).1])
        (by simp [(ha.2.1 (by decide)).2]) (by simp [ha.2.2 (by decide)])
    · have h1 := hd (mk 0 1 0 0) (by rw [mem_sgr]; simp)
      have h2 := hd (mk 0 0 1 0) (by rw [mem_sgr]; simp)
      simp at h1 h2
      exact ext4 (by simp [ha.1 (by decide)]) (by simp [h2.resolve_left hσ]) (by simp [h1.resolve_left hσ])
        (by simp [ha.2.2 (by decide)])
    · have := hd 1 (by rw [mem_sgr]; simp)
      simp at this
      exact ext4 (by simp [ha.1 (by decide)]) (by simp [(ha.2.1 (by decide)).1])
        (by simp [(ha.2.1 (by decide)).2]) (by simp [this.resolve_left hσ])

/-- `ℙ¹ × ℙ¹`, with `deg(xy) = 1`. -/
noncomputable abbrev S : NRing := Sring 1 one_ne_zero
/-- The same ring with the degree map reversed. -/
noncomputable abbrev Sneg : NRing := Sring (-1) (by norm_num)

theorem Sring_prim1 (σ : ℚ) (hσ : σ ≠ 0) (a : SA) (ha : (Sring σ hσ).prim 1 a) : cp a = 0 ∧ cs a = 0 ∧ cr a = -cq a := by
  obtain ⟨hg, hL⟩ := ha
  change a ∈ sgr 1 at hg
  rw [mem_sgr] at hg
  change mk 0 1 1 0 ^ (2 + 1 - 2 * 1) * a = 0 at hL
  have := congrArg cs hL
  simp [pow_one, hg.1 (by decide), hg.2.2 (by decide)] at this
  exact ⟨hg.1 (by decide), hg.2.2 (by decide), by linarith⟩

theorem Sring_q1 (σ : ℚ) (hσ : σ ≠ 0) (a : SA) (ha : (Sring σ hσ).prim 1 a) :
    (Sring σ hσ).q 1 a a = 2 * σ * cq a ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := Sring_prim1 σ hσ a ha
  change (-1) ^ 1 * (σ • sdeg) (a * a * mk 0 1 1 0 ^ (2 - 2 * 1)) = 2 * σ * cq a ^ 2
  simp [sdeg, pow_two, h1, h2, h3]
  ring

/-- **The Hodge-type conjecture in codimension 1 on `ℙ¹ × ℙ¹`** (a known case: the Hodge index theorem). -/
theorem S_hodge1 : S.HodgeType 1 := by
  intro _ a ha ha0
  show 0 < (Sring 1 one_ne_zero).q 1 a a
  rw [Sring_q1 1 one_ne_zero a ha]
  obtain ⟨h1, h2, h3⟩ := Sring_prim1 1 one_ne_zero a ha
  have hq : cq a ≠ 0 := by
    intro hq
    apply ha0
    exact ext4 (by simp [h1]) (by simp [hq]) (by simp [h3, hq]) (by simp [h2])
  positivity

/-- **The Hodge-type statement can fail**: with the degree map reversed, the primitive class `x − y` has `q < 0`. -/
theorem Sneg_not_hodge1 : ¬ Sneg.HodgeType 1 := by
  intro h
  have hp : Sneg.prim 1 (mk 0 1 (-1) 0) := by
    refine ⟨?_, ?_⟩
    · change mk 0 1 (-1) 0 ∈ sgr 1; rw [mem_sgr]; simp
    · change mk 0 1 1 0 ^ (2 + 1 - 2 * 1) * mk 0 1 (-1) 0 = 0
      exact ext4 (by simp [pow_one]) (by simp [pow_one]) (by simp [pow_one]) (by simp [pow_one])
  have hne : mk 0 1 (-1) 0 ≠ 0 := fun h0 => by simpa using congrArg cq h0
  have := h (by decide) _ hp hne
  rw [Sring_q1 (-1) (by norm_num) _ hp] at this
  simp at this
  norm_num at this

end GaiMua.Research.StandardConjectures
