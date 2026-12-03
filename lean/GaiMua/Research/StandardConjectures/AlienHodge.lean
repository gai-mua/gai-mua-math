import GaiMua.Research.StandardConjectures.RSLTheory
import GaiMua.Research.StandardConjectures.Sl2Unique

/-!
# Alien Hodge Motives: the wall theorems (M5, plan v20, D83–D84)

An **Alien Hodge Motive** (AHM) of weight `w` consists of the following data:

* the local realizations of a motive at every finite place, with their quadratic forms (`ℓ`-adic for `ℓ ≠ p`, and the
  Frobenius-fixed crystalline structure at `p`);
* its Frobenius blocks;
* its numerical algebraic classes;
* a mixed structure (weight filtration and nilpotent `N`; `N = 0` is the pure case);
* the **alien Hodge signature** of each block. This is the archimedean signature the block would carry on a lift whose
  Hodge filtration is its Newton filtration: a slope-`0`/slope-`w` block is of type `(w, 0) + (0, w)`, and a slope-`w/2`
  block is of type `(w/2, w/2)`.

This file proves the statements on which the arithmetic wall rests. Local data are recorded as in the local-invariant
checker of ring R1, by the Hasse invariants `hasse f p` of diagonal forms.

* `binary_sign_criterion`, `ahm_T1`: **the Tate-free wall criterion.** Let `B` be a binary Tate block with positive
  discriminant `d` and local Hasse invariants `e p`. If `B` contains an algebraic class of value `r`, then `r > 0` if and
  only if `β = ∏_p e p = 1`. No Tate conjecture is assumed: one algebraic class suffices.
* `ahm_dichotomy`: if `β = −1`, then no algebraic class of the block is positive. So "the block contains an algebraic
  class" (the Tate conjecture on `B`) and "its algebraic classes are positive" (the Hodge standard conjecture on `B`)
  cannot both hold. If `β = 1`, every algebraic class of the block is positive.
* `beta_line`: the Tate part of a wall is `L ⊕ V⁺`. When `L` carries a positive algebraic class, the invariant `β` of
  `V⁺` equals the product of the local Hasse invariants of the Tate part.
* `wall_equiv`, `wall_hr_iff_ahc`: **the wall is the Alien Hodge condition on the transcendental block.** At a wall
  point, `ε_ℓ(A) = κ_ℓ η_ℓ` for `ℓ ≠ p`, where `κ_ℓ` is computable and `η_ℓ` is the norm class of the hermitian form on
  `W`. Suppose the engine's local identity `ε_p · s_N · ∏ κ_ℓ = 1` holds; it follows from the product formula and the
  `p`-adic unit computation, and is checked at all 77 wall points. Then the Hodge standard conjecture on the wall
  holds if and only if `∏_{ℓ ≠ p} η_ℓ = s_N`. In words: the local hermitian classes of `W` glue to a global hermitian
  line with its alien Hodge sign.
* `ahc_of_tate_hr`: (Tate conjecture and Hodge standard conjecture on the Tate part) ⇒ the Alien Hodge condition. So
  the condition cannot be refuted unless the Tate conjecture and the Hodge standard conjecture are refuted together.
* `asl_hr`: the algebraic classes of a Tate block, embedded isometrically into a positive definite global alien space,
  are positive. This is the step from the Alien Hodge symbol law (ASL) to the arithmetic summit.
* `lambda_of_blocks`: **the block reduction of `B`.** If an algebra of correspondences contains an idempotent `π`
  commuting with the grading and with `L`, and contains the two diagonal blocks `πΛπ` and `(1 − π)Λ(1 − π)`, then it
  contains `Λ`. Applied to the Leray (perverse) projectors of a fibration, Lefschetz B is reduced to algebraicity of `Λ`
  on each block.

Each statement has a nonempty instance.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GaiMua.Research.StandardConjectures.AlienHodge

open GaiMua.Base.Hilbert

/-! ## The Tate-free criterion -/

/-- The wall invariant of a block: the product of its local Hasse invariants over a finite set of places. -/
def beta (S : Finset ℕ) (e : ℕ → ℤ) : ℤ := ∏ p ∈ S, e p

/-- **A binary form `⟨r, r d⟩` with `d > 0` is positive exactly when the product of its finite Hasse invariants is
`1`** (the real symbol `(r, r d)_∞` is `−1` exactly when `r < 0`; Hilbert's product formula). -/
theorem binary_sign_criterion {r d : ℤ} (hr : r ≠ 0) (hd : 0 < d) {S : Finset ℕ} (hS : Good S r (r * d)) :
    0 < r ↔ ∏ p ∈ S, GaiMua.Attack.hasse [r, r * d] p = 1 := by
  have hrd : r * d ≠ 0 := mul_ne_zero hr hd.ne'
  have pf := product_formula hr hrd hS
  unfold prodS at pf
  simp only [hasse_two]
  unfold hInf at pf
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · have : r * d < 0 := mul_neg_of_neg_of_pos hneg hd
    simp only [hneg, this, and_self, ↓reduceIte] at pf
    constructor
    · intro h; exact absurd h (not_lt.mpr hneg.le)
    · intro h; rw [h] at pf; norm_num at pf
  · have : ¬ r < 0 := not_lt.mpr hpos.le
    simp only [this, false_and, ↓reduceIte, one_mul] at pf
    exact ⟨fun _ => pf, fun _ => hpos⟩

/-- **AHM-T1 (the Tate-free wall criterion).** A binary Tate block with discriminant `d > 0` and local Hasse invariants
`e`: if an algebraic class of value `r` lies in it (so that at every place the block is `⟨r, r d⟩`), then `r > 0` if
and only if `β = 1`. -/
theorem ahm_T1 {r d : ℤ} (hr : r ≠ 0) (hd : 0 < d) {S : Finset ℕ} (hS : Good S r (r * d)) (e : ℕ → ℤ)
    (he : ∀ p ∈ S, e p = GaiMua.Attack.hasse [r, r * d] p) : 0 < r ↔ beta S e = 1 := by
  unfold beta
  rw [Finset.prod_congr rfl he]
  exact binary_sign_criterion hr hd hS

/-- The Hodge standard conjecture on the algebraic classes of a block, given the values `R` of its algebraic
classes. -/
def HRBlock (R : Set ℤ) : Prop := ∀ r ∈ R, 0 < r

/-- **The dichotomy.** For a binary block (discriminant `d > 0`, local invariants `e`) whose algebraic classes have
values in `R` (each nonzero, and each exhibiting the block locally as `⟨r, r d⟩`):
* `β = 1` ⇒ the Hodge standard conjecture holds on the block, whether or not the Tate conjecture holds;
* `β = −1` ⇒ the block cannot both contain an algebraic class and satisfy the Hodge standard conjecture. -/
theorem ahm_dichotomy {d : ℤ} (hd : 0 < d) {S : Finset ℕ} (e : ℕ → ℤ) (R : Set ℤ)
    (hR : ∀ r ∈ R, r ≠ 0 ∧ Good S r (r * d) ∧ ∀ p ∈ S, e p = GaiMua.Attack.hasse [r, r * d] p) :
    (beta S e = 1 → HRBlock R) ∧ (beta S e = -1 → ¬ (R.Nonempty ∧ HRBlock R)) := by
  refine ⟨fun hb r hr => ?_, fun hb ⟨⟨r, hr⟩, hpos⟩ => ?_⟩
  · obtain ⟨h0, hg, he⟩ := hR r hr
    exact (ahm_T1 h0 hd hg e he).mpr hb
  · obtain ⟨h0, hg, he⟩ := hR r hr
    have := (ahm_T1 h0 hd hg e he).mp (hpos r hr)
    rw [hb] at this
    norm_num at this

/-! ## The Tate part `L ⊕ V⁺` of a wall -/

/-- **The line correction.** If the line `L` carries a positive algebraic class of value `rL` and the Tate part has
discriminant `dA > 0`, the invariant of the Tate part, `∏ ε(A) = ∏ ε(V⁺) (rL, dA rL)`, equals that of `V⁺`. -/
theorem beta_line {rL dA : ℤ} (hL : 0 < rL) (hdA : 0 < dA) {S : Finset ℕ} (hS : Good S rL (dA * rL))
    (eA eV : ℕ → ℤ) (hA : ∀ p ∈ S, eA p = eV p * GaiMua.Attack.hilbert rL (dA * rL) p) :
    beta S eA = beta S eV := by
  have h0 : dA * rL ≠ 0 := mul_ne_zero hdA.ne' hL.ne'
  have pf := product_formula hL.ne' h0 hS
  unfold prodS hInf at pf
  have : ¬ (rL < 0 ∧ dA * rL < 0) := fun h => absurd h.1 (not_lt.mpr hL.le)
  simp only [this, ↓reduceIte, one_mul] at pf
  unfold beta
  rw [Finset.prod_congr rfl hA, Finset.prod_mul_distrib, pf, mul_one]

/-! ## The wall is the Alien Hodge condition -/

/-- `x² = 1` for a sign. -/
theorem sign_sq {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by rcases hx with rfl | rfl <;> norm_num

/-- **The Alien Hodge condition on the transcendental block** `W` at a wall point. The norm classes `η_ℓ` of the
hermitian form on `W` (ℓ ≠ p) are those of a global hermitian line of alien Hodge sign. `W` has slopes `0` and `w`,
hence alien Hodge type `(w, 0) + (0, w)`, on which the form is positive; the line is `μ · N` with `N` the rational
model of sign `s_N`, and the product formula for `(μ, Δ)` gives `∏_{ℓ ≠ p} η_ℓ = (μ, Δ)_∞ = s_N`. -/
def AHC_W (S : Finset ℕ) (p₀ : ℕ) (η : ℕ → ℤ) (sN : ℤ) : Prop := ∏ ℓ ∈ S.erase p₀, η ℓ = sN

/-- **The wall equivalence.** At a wall point with bad set `S ∋ p₀`, write the local invariants of the Tate part as
`ε_ℓ = κ_ℓ η_ℓ` for `ℓ ≠ p₀` and `ε_{p₀} = ε_p` (Ogus). Suppose the engine's local identity
`(∏_{ℓ ≠ p₀} κ_ℓ) · ε_p · s_N = 1` holds. Then `β = 1` if and only if the Alien Hodge condition holds. -/
theorem wall_equiv {S : Finset ℕ} {p₀ : ℕ} (hp₀ : p₀ ∈ S) (εA κ η : ℕ → ℤ) (εp sN : ℤ)
    (hsN : sN = 1 ∨ sN = -1) (hη : ∀ ℓ ∈ S.erase p₀, η ℓ = 1 ∨ η ℓ = -1)
    (hA : ∀ ℓ ∈ S.erase p₀, εA ℓ = κ ℓ * η ℓ) (hp : εA p₀ = εp)
    (hκ : (∏ ℓ ∈ S.erase p₀, κ ℓ) * εp * sN = 1) :
    beta S εA = 1 ↔ AHC_W S p₀ η sN := by
  unfold beta AHC_W
  rw [← Finset.mul_prod_erase S εA hp₀, hp, Finset.prod_congr rfl hA, Finset.prod_mul_distrib]
  have hs := sign_sq hsN
  have hK : (∏ ℓ ∈ S.erase p₀, κ ℓ) * εp = sN := by
    calc (∏ ℓ ∈ S.erase p₀, κ ℓ) * εp = (∏ ℓ ∈ S.erase p₀, κ ℓ) * εp * (sN * sN) := by rw [hs, mul_one]
      _ = ((∏ ℓ ∈ S.erase p₀, κ ℓ) * εp * sN) * sN := by ring
      _ = sN := by rw [hκ, one_mul]
  have hP : (∏ ℓ ∈ S.erase p₀, η ℓ) = 1 ∨ (∏ ℓ ∈ S.erase p₀, η ℓ) = -1 := by
    refine Finset.prod_induction _ (fun x => x = 1 ∨ x = -1) (fun a b ha hb => ?_) (Or.inl rfl) hη
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  calc εp * ((∏ ℓ ∈ S.erase p₀, κ ℓ) * ∏ ℓ ∈ S.erase p₀, η ℓ) = 1
        ↔ sN * ∏ ℓ ∈ S.erase p₀, η ℓ = 1 := by rw [← hK]; constructor <;> intro h <;> linarith [h]
    _ ↔ ∏ ℓ ∈ S.erase p₀, η ℓ = sN := by
        rcases hsN with rfl | rfl <;> rcases hP with h | h <;> rw [h] <;> norm_num

/-- **The Hodge standard conjecture at a wall is the Alien Hodge condition on `W`.** Combine `ahm_T1` for `V⁺`,
`beta_line` for the line, and `wall_equiv`: an algebraic class of value `r` in `V⁺` is positive if and only if the
local hermitian classes of the transcendental block glue with the alien Hodge sign. -/
theorem wall_hr_iff_ahc {r rL dA : ℤ} (hr : r ≠ 0) (hL : 0 < rL) (hdA : 0 < dA) {S : Finset ℕ} {p₀ : ℕ}
    (hp₀ : p₀ ∈ S) (hS : Good S r (r * (dA * rL))) (hSL : Good S rL (dA * rL)) (εA εV κ η : ℕ → ℤ) (εp sN : ℤ)
    (hV : ∀ p ∈ S, εV p = GaiMua.Attack.hasse [r, r * (dA * rL)] p)
    (hAV : ∀ p ∈ S, εA p = εV p * GaiMua.Attack.hilbert rL (dA * rL) p)
    (hsN : sN = 1 ∨ sN = -1) (hη : ∀ ℓ ∈ S.erase p₀, η ℓ = 1 ∨ η ℓ = -1)
    (hA : ∀ ℓ ∈ S.erase p₀, εA ℓ = κ ℓ * η ℓ) (hp : εA p₀ = εp)
    (hκ : (∏ ℓ ∈ S.erase p₀, κ ℓ) * εp * sN = 1) :
    0 < r ↔ AHC_W S p₀ η sN := by
  rw [ahm_T1 hr (mul_pos hdA hL) hS εV hV, ← beta_line hL hdA hSL εA εV hAV]
  exact wall_equiv hp₀ εA κ η εp sN hsN hη hA hp hκ

/-- **The Alien Hodge condition follows from the Tate conjecture and the Hodge standard conjecture on the Tate part.**
If the Tate part is spanned by algebraic classes forming a positive definite rational form (a ternary diagonal form
`⟨a₁, a₂, a₃⟩` whose local Hasse invariants are the `εA ℓ`), then `β = 1` (`bit_by_hasse`), and the condition holds by
`wall_equiv`. So the condition can be refuted only together with the Tate and Hodge standard conjectures. -/
theorem ahc_of_tate_hr {a₁ a₂ a₃ : ℤ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) {S : Finset ℕ}
    (g₁₂ : Good S a₁ a₂) (g₁₃ : Good S a₁ a₃) (g₂₃ : Good S a₂ a₃) {p₀ : ℕ} (hp₀ : p₀ ∈ S)
    (εA κ η : ℕ → ℤ) (εp sN : ℤ)
    (hloc : ∀ p ∈ S, εA p = GaiMua.Attack.hilbert a₁ a₂ p * GaiMua.Attack.hilbert a₁ a₃ p *
      GaiMua.Attack.hilbert a₂ a₃ p)
    (hsN : sN = 1 ∨ sN = -1) (hη : ∀ ℓ ∈ S.erase p₀, η ℓ = 1 ∨ η ℓ = -1)
    (hA : ∀ ℓ ∈ S.erase p₀, εA ℓ = κ ℓ * η ℓ) (hp : εA p₀ = εp)
    (hκ : (∏ ℓ ∈ S.erase p₀, κ ℓ) * εp * sN = 1) :
    AHC_W S p₀ η sN := by
  have hb : beta S εA = 1 := by
    unfold beta
    rw [Finset.prod_congr rfl hloc]
    exact (RSLTheory.bit_by_hasse a₁ a₂ a₃ h₁.ne' h₂.ne' h₃.ne' (mul_pos (mul_pos h₁ h₂) h₃) S g₁₂ g₁₃ g₂₃).mp ⟨h₁, h₂, h₃⟩
  exact (wall_equiv hp₀ εA κ η εp sN hsN hη hA hp hκ).mp hb

/-! ## The block reduction of Lefschetz B -/

section Blocks

attribute [local instance] LieRing.ofAssociativeRing

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- An idempotent that commutes with `h` and `e` cuts an `sl₂`-triple into its two diagonal blocks: the sum of the
blocks of `f` is again a dual operator, hence `f` itself. -/
theorem f_eq_blocks {h e f π : Module.End K V} (t : IsSl2Triple h e f) (hπ : π * π = π) (hπh : π * h = h * π)
    (hπe : π * e = e * π) : f = π * f * π + (1 - π) * f * (1 - π) := by
  set ρ : Module.End K V := 1 - π with hρ
  have hρρ : ρ * ρ = ρ := by rw [hρ, sub_mul, one_mul, mul_sub, mul_one, hπ, sub_self, sub_zero]
  have hρh : ρ * h = h * ρ := by rw [hρ, sub_mul, mul_sub, one_mul, mul_one, hπh]
  have hρe : ρ * e = e * ρ := by rw [hρ, sub_mul, mul_sub, one_mul, mul_one, hπe]
  have hsum : π + ρ = 1 := by rw [hρ]; abel
  -- conjugation by an idempotent commuting with x: [x, κ y κ] = κ [x, y] κ
  have cut : ∀ κ : Module.End K V, κ * κ = κ → ∀ x y : Module.End K V, κ * x = x * κ →
      ⁅x, κ * y * κ⁆ = κ * ⁅x, y⁆ * κ := by
    intro κ _ x y hx
    have e1 : x * (κ * y * κ) = κ * (x * y) * κ := by
      calc x * (κ * y * κ) = (x * κ) * y * κ := by simp only [mul_assoc]
        _ = (κ * x) * y * κ := by rw [hx]
        _ = κ * (x * y) * κ := by simp only [mul_assoc]
    have e2 : κ * y * κ * x = κ * (y * x) * κ := by
      calc κ * y * κ * x = κ * y * (κ * x) := by simp only [mul_assoc]
        _ = κ * y * (x * κ) := by rw [hx]
        _ = κ * (y * x) * κ := by simp only [mul_assoc]
    rw [Ring.lie_def, Ring.lie_def, e1, e2, mul_sub, sub_mul]
  have hh : π * h * π + ρ * h * ρ = h := by
    rw [mul_assoc, ← hπh, ← mul_assoc, hπ, mul_assoc ρ, ← hρh, ← mul_assoc, hρρ, ← add_mul, hsum, one_mul]
  have he : π * e * π + ρ * e * ρ = e := by
    rw [mul_assoc, ← hπe, ← mul_assoc, hπ, mul_assoc ρ, ← hρe, ← mul_assoc, hρρ, ← add_mul, hsum, one_mul]
  have key : IsSl2Triple h e (π * f * π + ρ * f * ρ) :=
    { h_ne_zero := t.h_ne_zero
      lie_e_f := by
        rw [lie_add, cut π hπ e f hπe, cut ρ hρρ e f hρe, t.lie_e_f, hh]
      lie_h_e_nsmul := t.lie_h_e_nsmul
      lie_h_f_nsmul := by
        rw [lie_add, cut π hπ h f hπh, cut ρ hρρ h f hρh, t.lie_h_f_nsmul, mul_neg, neg_mul, mul_neg, neg_mul,
          ← neg_add, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, ← smul_add] }
  exact lambda_unique t key

/-- **The block reduction of Lefschetz B.** An algebra of correspondences `A` that contains an idempotent `π`
commuting with the grading `h` and the Lefschetz operator `e`, and contains the two diagonal blocks of `Λ = f`,
contains `Λ`. -/
theorem lambda_of_blocks {h e f π : Module.End K V} (t : IsSl2Triple h e f) (A : Subalgebra K (Module.End K V))
    (hπ : π * π = π) (hπh : π * h = h * π) (hπe : π * e = e * π) (h1 : π * f * π ∈ A)
    (h2 : (1 - π) * f * (1 - π) ∈ A) : f ∈ A := by
  rw [f_eq_blocks t hπ hπh hπe]
  exact A.add_mem h1 h2

end Blocks

/-! ## The global alien space: the Alien Hodge symbol law (ASL) gives the Hodge standard conjecture -/

/-- **ASL ⇒ HR.** If the algebraic classes `A` of a Tate block embed isometrically, as a rational quadratic space,
into a global alien space `U` whose form is positive definite (the alien Hodge type of a slope-`w/2` block is
`(w/2, w/2)`), then the form on `A` is positive definite. This is the step from the conjecture to the arithmetic
summit; the content of ASL is the existence of the embedding. -/
theorem asl_hr {A U : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup U] [Module ℚ U] (qA : A → ℚ) (qU : U → ℚ)
    (ι : A →ₗ[ℚ] U) (hι : Function.Injective ι) (hiso : ∀ a, qU (ι a) = qA a) (hU : ∀ u, u ≠ 0 → 0 < qU u) :
    ∀ a, a ≠ 0 → 0 < qA a := by
  intro a ha
  rw [← hiso]
  exact hU _ fun h => ha (hι (h.trans (map_zero ι).symm))

/-! ## Nonempty instances (G-NONVACUOUS) -/

/-- `binary_sign_criterion` on `⟨1, 1⟩`, `S = {2}`. -/
theorem binary_nonvacuous : ∏ p ∈ ({2} : Finset ℕ), GaiMua.Attack.hasse [1, 1 * 1] p = 1 := by
  have hg : Good {2} 1 (1 * 1) := by
    refine ⟨by simp [Nat.prime_two], by simp, ?_, ?_⟩ <;>
    · intro p hp hd
      exfalso
      have h1 : ((p : ℤ) ∣ 1) := by simpa using hd
      have := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h1
      exact hp.one_lt.ne' (by exact_mod_cast this)
  exact (binary_sign_criterion one_ne_zero one_pos hg).mp one_pos

/-- `wall_equiv` with trivial local data: `S = {2}`, `p₀ = 2`. -/
theorem wall_nonvacuous : beta {2} (fun _ => 1) = 1 ↔ AHC_W {2} 2 (fun _ => 1) 1 :=
  wall_equiv (by simp) (fun _ => 1) (fun _ => 1) (fun _ => 1) 1 1 (Or.inl rfl) (fun _ _ => Or.inl rfl)
    (fun _ _ => by simp) rfl (by simp)

end GaiMua.Research.StandardConjectures.AlienHodge
