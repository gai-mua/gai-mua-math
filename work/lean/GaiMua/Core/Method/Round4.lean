module

public import GaiMua.Core.Method.Families.EffectiveModule
public import GaiMua.Core.Method.Families.Involution
public import GaiMua.Core.Method.Families.Chain
public import GaiMua.Core.Method.Families.RouteM
public import Mathlib.Algebra.Polynomial.Roots
public import GaiMua.Core.Method.Literature

/-!
# The instances of the fourth ladder round (M4.5-6; `work/m4/ladder-round4.json`)

The certificates the registry gives, role by role, for the instances the kernel service assembles in round 4
(`method.check`, `GaiMua.Method.Entries`):

* R-10 — `amplify.effective-module` on a module of weight two whose remainder carries the sign `−1`: the sign alone
  is enough (`r10`);
* R-11 — `positivity.involution` on `H¹` of the elliptic curve `y² = x³ + x` over `𝔽₅`: Frobenius `diag(1 + 2i,
  1 − 2i)` with its Rosati adjoint, `F† F = 5`, so every eigenvalue has modulus `√5` (`r11`);
* R-14 — `multiplicity.chain` with the nonvanishing of the auxiliary polynomial: a polynomial over `ℚ` vanishing to
  order `m` at `N` points has `m N ≤ deg` — the counting step of Stepanov's method (`stepanov_count`); the
  nonvanishing is used to certify the orders (`toy_mult`);
* route M — `motivic.domination`, `polarization.lift`, `local.window` on their nonempty instances.
-/

@[expose] public section

namespace GaiMua.Method.Round4

open GaiMua.Method Polynomial ComplexConjugate

/-! ## R-10 -/

/-- The instance: `V = {q}`, no kernel, sign `−1`, remainder `−qⁿᵏ`. -/
noncomputable def r10 (q : ℝ) : EffectiveModule.Inst :=
  ⟨{(q : ℂ)}, fun _ => 0, fun k n => -(((q : ℂ) ^ n) ^ k), fun _ => -1, q, 1, fun _ => 0, fun _ => 1⟩

theorem r10_c0 (q : ℝ) : EffectiveModule.c0 (r10 q) := fun k _ =>
  ⟨by simp [r10], fun n => by simp [r10, EffectiveModule.tr_single, EffectiveModule.tr_empty]⟩

theorem r10_c1 (q : ℝ) (hq : 1 ≤ q) : EffectiveModule.c1 (r10 q) := fun k _ n _ => by
  have hq0 : 0 ≤ q := by linarith
  simp only [r10, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0, add_zero, mul_one, one_mul,
    Real.rpow_natCast]
  rw [← pow_mul, ← pow_mul, mul_comm]

theorem r10_c2 (q : ℝ) (hq : 1 ≤ q) : EffectiveModule.c2 (r10 q) := ⟨hq, by simp [r10]⟩

/-! ## R-11 -/

/-- Frobenius on `H¹` of `y² = x³ + x` over `𝔽₅` (trace 2, determinant 5) and its Rosati adjoint. -/
noncomputable def r11 : Involution.Inst (Fin 2 → ℂ) :=
  ⟨Involution.std, Involution.diag (1 + 2 * Complex.I) (1 - 2 * Complex.I),
    Involution.diag (1 - 2 * Complex.I) (1 + 2 * Complex.I), 5⟩

theorem r11_c0 : Involution.c0 r11 := Involution.std_c0

theorem r11_c1 : Involution.c1 r11 := fun x y => by
  simp only [r11, Involution.diag_apply, Involution.std, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul,
    map_add, map_sub, map_one, map_ofNat, Complex.conj_I]
  ring

theorem r11_c2 : Involution.c2 r11 := fun x => by
  simp only [r11, Involution.diag_apply]
  funext j
  fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-! ## R-13 -/

/-- **R-13: a role filled by a weapon card, through the literature interface.** With the `n`-torsion count of an
abelian variety of dimension `g` in characteristic 0 (Mumford; `N n` the number of `n`-torsion points) as a
hypothesis, the `ℓ`-power torsion grows as `(ℓ^{2g})^k` — the rank
`2g` of the Tate module, the effective-module role of Deligne-type amplification on `H¹`. The conclusion is
conditional: `method.closure` lists the input with its source and status. -/
theorem r13 (N : ℕ → ℕ) (g ℓ : ℕ) (hℓ : 0 < ℓ)
    (h : Lit "AbelianTorsionCard" (∀ n : ℕ, 0 < n → N n = n ^ (2 * g))) :
    ∀ k : ℕ, N (ℓ ^ k) = (ℓ ^ (2 * g)) ^ k := fun k => by
  rw [h.holds (ℓ ^ k) (pow_pos hℓ k), ← pow_mul, ← pow_mul, mul_comm]

/-! ## R-14 -/

/-- The instance: the points `T ⊆ ℕ` (read in `ℚ`), the chain `j ↦ j` of length `m`, the degree of `f`. -/
noncomputable def r14 (f : ℚ[X]) (T : Finset ℕ) (m : ℕ) : Chain.Inst := ⟨T, m, fun j _ => j, f.natDegree⟩

theorem r14_c0 (f : ℚ[X]) (T : Finset ℕ) (m : ℕ) : Chain.c0 (r14 f T m) := fun _ _ _ _ => le_rfl

/-- The size role: a polynomial has at most `deg` roots counted with multiplicity. (The nonvanishing of the auxiliary
polynomial enters where the multiplicities are certified: Mathlib's `rootMultiplicity a 0 = 0` makes `hm` force
`m = 0` or `T = ∅` for `f = 0`, and `toy_mult` uses `toy_ne`.) -/
theorem r14_c1 (f : ℚ[X]) (T : Finset ℕ) (m : ℕ) (hm : ∀ a ∈ T, m ≤ f.rootMultiplicity (a : ℚ)) :
    Chain.c1 (r14 f T m) := by
  show ∑ a ∈ T, m ≤ f.natDegree
  calc ∑ a ∈ T, m ≤ ∑ a ∈ T, f.roots.count (a : ℚ) := Finset.sum_le_sum fun a ha => by
        rw [count_roots]; exact hm a ha
    _ = ∑ b ∈ T.image (Nat.cast : ℕ → ℚ), f.roots.count b :=
        (Finset.sum_image (f := fun b : ℚ => f.roots.count b) (s := T) (g := Nat.cast)
          fun _ _ _ _ h => Nat.cast_injective h).symm
    _ ≤ ∑ b ∈ f.roots.toFinset, f.roots.count b :=
        Finset.sum_le_sum_of_ne_zero fun b _ hb => Multiset.mem_toFinset.mpr (Multiset.count_ne_zero.mp hb)
    _ = Multiset.card f.roots := Multiset.toFinset_sum_count_eq _
    _ ≤ f.natDegree := card_roots' f

/-- **R-14: the counting step of Stepanov's method**, through the multiplicity chain. -/
theorem stepanov_count (f : ℚ[X]) (T : Finset ℕ) (m : ℕ)
    (hm : ∀ a ∈ T, m ≤ f.rootMultiplicity (a : ℚ)) : m * T.card ≤ f.natDegree :=
  Chain.sound (r14 f T m) (certified2.2 ⟨r14_c0 f T m, r14_c1 f T m hm⟩)

/-- The toy polynomial `X² (X − 1)²`: order 2 at the points 0 and 1. -/
noncomputable def toy : ℚ[X] := X ^ 2 * (X - 1) ^ 2

theorem toy_ne : toy ≠ 0 := by
  unfold toy
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_sub_C_ne_zero 1))

theorem toy_mult : ∀ a ∈ ({0, 1} : Finset ℕ), 2 ≤ toy.rootMultiplicity (a : ℚ) := by
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rw [le_rootMultiplicity_iff toy_ne]
  rcases ha with rfl | rfl
  · exact ⟨(X - 1) ^ 2, by simp [toy]⟩
  · exact ⟨X ^ 2, by simp [toy, mul_comm]⟩

theorem toy_c1 : Chain.c1 (r14 toy {0, 1} 2) := r14_c1 toy {0, 1} 2 toy_mult

end GaiMua.Method.Round4
