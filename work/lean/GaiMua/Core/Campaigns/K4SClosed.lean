module

public import GaiMua.Core.Campaigns.K4S
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# K4-S: the closed form of `R` on the quadratic residues, and the sign rule K4S-C1 (M4-8, rung R-8)

For a prime `q ≡ 1 (mod 4)` and the weight `res` of the quadratic residues (`1` on the nonzero squares of `𝔽_q`, `0`
elsewhere), the remainder of the identity `q N = M^{k+1} + R` (`GaiMua.Campaigns.K4S.identity`) has the closed form

  `R(res, k) = ((q − 1)/2)² · aₖ`,  `a₀ = 2`, `a₁ = −1`, `a_{k+2} = −a_{k+1} + c aₖ`,  `c = (q − 1)/4`

(`closed_form`). The proof follows the transfer recursion of K4-S:

* on a residue `y`, the transfer `K_h` of `res` is `g(h) = Σ_z ψ(h z) res(z)`, because multiplication by `y` permutes the
  residues (`K_res`); so `U_k = g(h)^k res` and `T_h = g(h)^k (q − 1)/2` (`U_res`, `T_res`);
* with the quadratic character `χ` and the Gauss sum `G = Σ χ(z) ψ(z)`, `g(h) = (χ(h) G − 1)/2` (`g_eq`): `α = (G − 1)/2`
  on residues, `β = (−G − 1)/2` on non-residues, and `R = ((q − 1)/2)² (αᵏ + βᵏ)`;
* `α + β = −1` and `αβ = (1 − G²)/4 = −c`, since `G² = χ(−1) q = q` for `q ≡ 1 (mod 4)` (Mathlib's `gaussSum_sq` and
  `quadraticChar_neg_one`); so `αᵏ + βᵏ` satisfies the recurrence of `a`.

The sign rule follows from the closed form (`sign_rule`): `bₖ = (−1)ᵏ aₖ` satisfies `b_{k+2} = b_{k+1} + c bₖ` with
`b₀ = 2`, `b₁ = 1`, so it is positive for `c ≥ 1`; with `n = k + 1` variables, `R` has the sign `(−1)^{n+1}`
(`k4s_c1`). Provenance (D48, D50): the recurrence was mined from the kernel's counts by the engine's conjecture
pipeline and the reduction of the sign rule to it was the engine's proposal; this proof is a proposal of the session
model, recorded as such, and checked by the kernel.
-/

@[expose] public section

open Finset ZMod

namespace GaiMua.Campaigns.K4SClosed

open GaiMua.Campaigns.K4S

/-! ## The recurrence and the sign rule -/

/-- **The sign rule from the recurrence.** -/
@[gaimua_req "GM-MCL-026"]
theorem sign_rule (c : ℤ) (hc : 1 ≤ c) (f : ℕ → ℤ) (h0 : f 0 = 2) (h1 : f 1 = -1)
    (hs : ∀ k, f (k + 2) = -f (k + 1) + c * f k) : ∀ k, 0 < (-1) ^ k * f k := by
  have key : ∀ k, 0 < (-1) ^ k * f k ∧ 0 < (-1) ^ (k + 1) * f (k + 1) := by
    intro k
    induction k with
    | zero => simp [h0, h1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e : (-1 : ℤ) ^ (k + 1 + 1) * f (k + 1 + 1) = (-1) ^ (k + 1) * f (k + 1) + c * ((-1) ^ k * f k) := by
        rw [hs k]; ring
      rw [e]
      have := mul_pos (show (0 : ℤ) < c by omega) ih.1
      linarith [ih.2]
  exact fun k => (key k).1

/-- The recurrence `a₀ = 2`, `a₁ = −1`, `a_{k+2} = −a_{k+1} + c aₖ`. -/
def a (c : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => -1
  | k + 2 => -a c (k + 1) + c * a c k

/-! ## The residues and the quadratic character -/

variable {q : ℕ} [hq : Fact q.Prime]

/-- The weight of the quadratic residues of `𝔽_q`. -/
noncomputable def res (x : ZMod q) : ℂ := if x ≠ 0 ∧ IsSquare x then 1 else 0

/-- The quadratic character of `𝔽_q`, with complex values. -/
noncomputable def χ : MulChar (ZMod q) ℂ := (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)

theorem χ_apply (x : ZMod q) : (χ : MulChar (ZMod q) ℂ) x = ((quadraticChar (ZMod q) x : ℤ) : ℂ) := rfl

theorem ringChar_ne_two (h4 : q % 4 = 1) : ringChar (ZMod q) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; omega

theorem χ_ne_one (h4 : q % 4 = 1) : (χ : MulChar (ZMod q) ℂ) ≠ 1 := by
  rw [χ, MulChar.ringHomComp_ne_one_iff (Int.cast_injective)]
  exact quadraticChar_ne_one (ringChar_ne_two h4)

theorem χ_quadratic : (χ : MulChar (ZMod q) ℂ).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod q)).comp _

theorem res_eq (x : ZMod q) : res x = if x = 0 then 0 else (1 + χ x) / 2 := by
  by_cases hx : x = 0
  · simp [res, hx]
  · rcases quadraticChar_dichotomy hx with h | h
    · have hs : IsSquare x := (quadraticChar_one_iff_isSquare hx).mp h
      simp [res, hx, hs, χ_apply, h]
    · have hs : ¬IsSquare x := quadraticChar_neg_one_iff_not_isSquare.mp h
      simp [res, hx, hs, χ_apply, h]

theorem res_zero_or_one (x : ZMod q) : res x = 0 ∨ res x = 1 := by
  unfold res; split_ifs <;> simp

theorem res_ne_zero {y : ZMod q} (hy : res y = 1) : y ≠ 0 := by
  intro h; simp [res, h] at hy

theorem χ_of_res {y : ZMod q} (hy : res y = 1) : (χ : MulChar (ZMod q) ℂ) y = 1 := by
  have hy0 := res_ne_zero hy
  rw [res_eq] at hy
  simp only [hy0, ↓reduceIte] at hy
  linear_combination 2 * hy

theorem res_mul {y : ZMod q} (hy : res y = 1) (z : ZMod q) : res (y * z) = res z := by
  have hy0 := res_ne_zero hy
  rw [res_eq, res_eq, map_mul, χ_of_res hy, one_mul]
  simp [hy0]

/-! ## The transfer on the residues -/

/-- `g(h) = Σ_z ψ(h z) res(z)`. -/
noncomputable def g (h : ZMod q) : ℂ := ∑ z, ψ (h * z) * res z

theorem K_res (h : ZMod q) {y : ZMod q} (hy : res y = 1) : K h res y = g h := by
  have hy0 := res_ne_zero hy
  simp only [K, g]
  refine Fintype.sum_bijective (fun z => y * z) (Units.mk0 y hy0).mulLeft_bijective
    (fun z => ψ (h * y * z) * res z) (fun w => ψ (h * w) * res w) fun z => ?_
  simp only [res_mul hy, mul_assoc]

theorem K_smul (h : ZMod q) (c : ℂ) (v : ZMod q → ℂ) (y : ZMod q) : K h (fun z => c * v z) y = c * K h v y := by
  simp only [K, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem U_res (h : ZMod q) : ∀ j y, U res h j y = g h ^ j * res y
  | 0, y => by simp [U]
  | j + 1, y => by
    have hU : U res h j = fun z => g h ^ j * res z := funext (U_res h j)
    simp only [U, hU, K_smul]
    rcases res_zero_or_one y with hy | hy
    · simp [hy]
    · rw [hy, K_res h hy]; ring

theorem T_res (k : ℕ) (h : ZMod q) : T res k h = g h ^ k * ∑ y : ZMod q, res y := by
  rw [T_eq_sum_U, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => U_res h k y

/-! ## The Gauss sum -/

/-- The Gauss sum of the quadratic character and the standard additive character. -/
noncomputable def G (q : ℕ) [Fact q.Prime] : ℂ := gaussSum (χ (q := q)) (stdAddChar (N := q))

theorem sum_χ (h4 : q % 4 = 1) : ∑ x : ZMod q, (χ : MulChar (ZMod q) ℂ) x = 0 :=
  MulChar.sum_eq_zero_of_ne_one (χ_ne_one h4)

theorem sum_res (h4 : q % 4 = 1) : ∑ y : ZMod q, res y = ((q : ℂ) - 1) / 2 := by
  have : ∀ y : ZMod q, res y = (1 + χ y) / 2 - (if y = 0 then 1 / 2 else 0) := by
    intro y
    rw [res_eq]
    by_cases hy : y = 0
    · simp [hy, MulChar.map_zero]
    · simp [hy]
  rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    sum_χ h4, Finset.sum_ite_eq']
  simp [ZMod.card]
  ring

theorem sum_ψ_ne (h : ZMod q) (hh : h ≠ 0) : ∑ z : ZMod q, ψ (h * z) = 0 := by
  have := sum_ψ_mul (q := q) h 1
  simp only [mul_one, hh, ↓reduceIte] at this
  exact this

theorem g_eq (h : ZMod q) (hh : h ≠ 0) : g h = ((χ : MulChar (ZMod q) ℂ) h * G q - 1) / 2 := by
  have hres : ∀ z : ZMod q, ψ (h * z) * res z =
      (ψ (h * z) + χ z * ψ (h * z)) / 2 - (if z = 0 then 1 / 2 else 0) := by
    intro z
    rw [res_eq]
    by_cases hz : z = 0
    · simp [hz, MulChar.map_zero, ψ]
    · simp [hz]; ring
  have hG : ∑ z : ZMod q, (χ : MulChar (ZMod q) ℂ) z * ψ (h * z) = χ h * G q := by
    have e := gaussSum_mulShift_eq (χ : MulChar (ZMod q) ℂ) stdAddChar (Units.mk0 h hh)
    rw [χ_quadratic.inv] at e
    simpa [gaussSum, AddChar.mulShift_apply, ψ, G] using e
  simp only [g]
  rw [Finset.sum_congr rfl fun z _ => hres z, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    sum_ψ_ne h hh, hG, Finset.sum_ite_eq']
  simp
  ring

theorem G_sq (h4 : q % 4 = 1) : G q ^ 2 = q := by
  have h1 : (χ : MulChar (ZMod q) ℂ) (-1) = 1 := by
    rw [χ_apply, quadraticChar_neg_one (ringChar_ne_two h4), ZMod.card, ZMod.χ₄_nat_one_mod_four h4]
    simp
  have e : G q ^ 2 = (χ : MulChar (ZMod q) ℂ) (-1) * (Fintype.card (ZMod q) : ℂ) :=
    gaussSum_sq (χ_ne_one h4) χ_quadratic (isPrimitive_stdAddChar q)
  rw [e, h1, ZMod.card, one_mul]

/-! ## The closed form -/

theorem sum_pow_g (h4 : q % 4 = 1) (k : ℕ) :
    ∑ h ∈ univ.erase (0 : ZMod q), g h ^ k = ((q : ℂ) - 1) / 2 * (((G q - 1) / 2) ^ k + ((-G q - 1) / 2) ^ k) := by
  have hpt : ∀ h ∈ univ.erase (0 : ZMod q), g h ^ k =
      (1 + χ h) / 2 * ((G q - 1) / 2) ^ k + (1 - χ h) / 2 * ((-G q - 1) / 2) ^ k := by
    intro h hmem
    have hh : h ≠ 0 := Finset.ne_of_mem_erase hmem
    rw [g_eq h hh]
    rcases quadraticChar_dichotomy hh with hc | hc
    · have : (χ : MulChar (ZMod q) ℂ) h = 1 := by rw [χ_apply, hc]; simp
      rw [this]; ring
    · have : (χ : MulChar (ZMod q) ℂ) h = -1 := by rw [χ_apply, hc]; simp
      rw [this]; ring
  have hχ : ∑ h ∈ univ.erase (0 : ZMod q), (χ : MulChar (ZMod q) ℂ) h = 0 := by
    have := sum_χ h4
    rwa [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod q)), MulChar.map_zero, zero_add] at this
  have hcard : ((univ.erase (0 : ZMod q)).card : ℂ) = (q : ℂ) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card, Nat.cast_sub hq.out.one_le, Nat.cast_one]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div,
    ← Finset.sum_div]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hχ, hcard]
  ring

/-- The power sums `αᵏ + βᵏ` of the two roots satisfy the recurrence. -/
theorem power_sums (α β c : ℂ) (hs : α + β = -1) (hp : α * β = -c) (f : ℕ → ℤ) (h0 : f 0 = 2) (h1 : f 1 = -1)
    (hc : ∀ k, (f (k + 2) : ℂ) = -(f (k + 1) : ℂ) + c * (f k : ℂ)) : ∀ k, (f k : ℂ) = α ^ k + β ^ k := by
  have key : ∀ k, (f k : ℂ) = α ^ k + β ^ k ∧ (f (k + 1) : ℂ) = α ^ (k + 1) + β ^ (k + 1) := by
    intro k
    induction k with
    | zero => refine ⟨by simp [h0]; norm_num, by simp [h1]; linear_combination (-1 : ℂ) * hs⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hc k, ih.1, ih.2]
      linear_combination (-(α ^ (k + 1) + β ^ (k + 1))) * hs + (α ^ k + β ^ k) * hp
  exact fun k => (key k).1

/-- **The closed form of `R` on the quadratic residues.** -/
@[gaimua_req "GM-MCL-026"]
theorem closed_form (h4 : q % 4 = 1) (f : ℕ → ℤ) (h0 : f 0 = 2) (h1 : f 1 = -1)
    (hs : ∀ k, f (k + 2) = -f (k + 1) + (((q - 1) / 4 : ℕ) : ℤ) * f k) (k : ℕ) :
    R (q := q) res k = ((((q - 1) / 2 : ℕ) : ℂ)) ^ 2 * ((f k : ℤ) : ℂ) := by
  obtain ⟨c, rfl⟩ : ∃ c, q = 4 * c + 1 := ⟨q / 4, by omega⟩
  have e2 : (4 * c + 1 - 1) / 2 = 2 * c := by omega
  have e4 : (4 * c + 1 - 1) / 4 = c := by omega
  rw [e4] at hs
  rw [e2]
  have hG := G_sq (q := 4 * c + 1) h4
  have hsum : (G (4 * c + 1) - 1) / 2 + (-G (4 * c + 1) - 1) / 2 = -1 := by ring
  have hprod : (G (4 * c + 1) - 1) / 2 * ((-G (4 * c + 1) - 1) / 2) = -(c : ℂ) := by
    have : (G (4 * c + 1) - 1) / 2 * ((-G (4 * c + 1) - 1) / 2) = (1 - G (4 * c + 1) ^ 2) / 4 := by ring
    rw [this, hG]; push_cast; ring
  have hf := power_sums _ _ (c : ℂ) hsum hprod f h0 h1 (fun k => by rw [hs k]; push_cast; ring) k
  have hT : ∀ h ∈ univ.erase (0 : ZMod (4 * c + 1)), T res k h = g h ^ k * (((4 * c + 1 : ℕ) : ℂ) - 1) / 2 := by
    intro h _
    rw [T_res, sum_res h4]; ring
  rw [R, Finset.sum_congr rfl hT, ← Finset.sum_div, ← Finset.sum_mul, sum_pow_g h4, hf]
  push_cast
  ring

/-- **K4S-C1.** For a prime `q ≡ 1 (mod 4)`, the residues and `n = k + 1 ≥ 2` variables, `R` is real and has the sign
`(−1)^{n+1} = (−1)ᵏ`. -/
@[gaimua_req "GM-MCL-026"]
theorem k4s_c1 (h4 : q % 4 = 1) (k : ℕ) :
    (R (q := q) res k).im = 0 ∧ 0 < (-1) ^ k * (R (q := q) res k).re := by
  have hq5 : 5 ≤ q := by
    have := hq.out.two_le
    rcases (show q = 2 ∨ q = 3 ∨ q = 4 ∨ 5 ≤ q by omega) with h | h | h | h
    · omega
    · omega
    · omega
    · exact h
  have hcf := closed_form h4 (a (((q - 1) / 4 : ℕ) : ℤ)) rfl rfl (fun k => rfl) k
  have hc1 : (1 : ℤ) ≤ (((q - 1) / 4 : ℕ) : ℤ) := by
    have h1 : 1 ≤ (q - 1) / 4 := by omega
    exact_mod_cast h1
  have hpos := sign_rule (((q - 1) / 4 : ℕ) : ℤ) hc1
    (a _) rfl rfl (fun k => rfl) k
  rw [hcf]
  refine ⟨by simp [← Complex.ofReal_natCast, ← Complex.ofReal_intCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul], ?_⟩
  have hre : ((((q - 1) / 2 : ℕ) : ℂ) ^ 2 * ((a (((q - 1) / 4 : ℕ) : ℤ) k : ℤ) : ℂ)).re =
      ((((q - 1) / 2 : ℕ) : ℝ) ^ 2 * (a (((q - 1) / 4 : ℕ) : ℤ) k : ℝ)) := by
    simp [← Complex.ofReal_natCast, ← Complex.ofReal_intCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rw [hre]
  have hm : (0 : ℝ) < (((q - 1) / 2 : ℕ) : ℝ) ^ 2 := by
    have : 0 < (q - 1) / 2 := by omega
    positivity
  have hpos' : (0 : ℝ) < (-1) ^ k * (a (((q - 1) / 4 : ℕ) : ℤ) k : ℝ) := by exact_mod_cast hpos
  nlinarith [mul_pos hm hpos']

end GaiMua.Campaigns.K4SClosed
