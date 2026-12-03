import GaiMua.Research.StandardConjectures.AlienHodgeIII

/-!
# Alien Hodge Motives — Node 1: the fixed-point theorem, the complete chain (plan v20.3, D87)

The arithmetic summit asks for the Hodge standard conjecture in codimension 2 on fourfolds over `F̄_q`. This file closes
the chain for the fourfold

  `X_{−1} : y² = x₁x₂x₃x₄ (1 − x₁)(1 − x₂)(1 − x₃)(1 − x₄)(1 + x₁x₂x₃x₄)`,

the fixed point of the hypergeometric family `H((1/2)⁵; 0⁵ | t)` under `t ↦ 1/t`, at every good prime `q ≡ 3 (mod 4)`
outside a finite set where the transcendental block is not Tate. The conclusion: **on the hypergeometric summand of
`H⁴(X_{−1} ⊗ F̄_q)`, the intersection form is positive definite on the algebraic classes.** The proof does not use the
Tate conjecture, a CM lift of `X_{−1}`, or the Alien Hodge conjecture.

**The chain.** Each step is either a theorem of this library (kernel) or a cited theorem (card), as indicated.

1. *(card P1, P2, P3; kernel `sigma_*`)* The involution `σ(x, y) = (1/x, y/∏xᵢ²)` of `X_{−1}` acts on the Betti
   summand `H_B = ℚ⁵` as the Levelt intertwiner. This is the signed anti-diagonal matrix `σ_H`, with `σ_H² = 1`,
   `B σ_H A = −σ_H`, `A σ_H B = −σ_H` (Beukers–Heckman generators `A`, `B`). It preserves the invariant form `S`.
   Its eigenspaces are `S_B` (rank 3, positive definite) and `C_B` (rank 2, form `diag(−4, −64)/256 ≅ ⟨−1, −1⟩`), and
   they are orthogonal. The other candidate intertwiner has eigenspace signatures `(2, 1)` and `(1, 1)`. These are
   impossible for sub-Hodge structures of type `(1,1,1,1,1)`, so it is excluded.
2. *(card P4)* The cup-product form is `c · S/256` with `c ∈ ℚ` and `c > 0`, because both forms have signature `(3, 2)`
   (Hodge–Riemann).
3. *(card P2)* For `ℓ ≠ q`: `C_ℓ ≅ ⟨−c, −c⟩`. The line `L` is the Tate line of `S_ℓ`. Its class is
   `u = 2c · (−Δ) > 0`, by `disc_similitude` applied to the transcendental block `W` (proper similitude with
   discriminant `Δ < 0`).
4. *(card P6, Serre IV.6 corollary; kernel `ogus_rank2`, `ogus_bridge`)* At `q ≡ 3 (mod 4)`, `C` is supersingular and
   its twisted crystal is a rank-2 supersingular K3 crystal. Hence (Ogus, σ₀ = 1) its Tate module is `q · U` with `U`
   non-neutral, and every algebraic class `r` of `C` has `(r, −1)_q = −1`.
5. *(kernel `line_pos`)* An algebraic class of `L` has the square class of `u`, so it is positive.
6. *(kernel `cm_block_pos`)* An algebraic class `r` of `C` is positive: the product formula, with `(r, −1)_ℓ =
   (−c, −1)_ℓ` for `ℓ ≠ q` (Serre IV.6 corollary) and step 4, as long as `q ∤ c`.
7. *(kernel `node1_hr`)* The algebraic classes split, through `σ`, into an orthogonal sum `Z⁺ ⊕ Z⁻` with `Z⁺ ⊂ L` and
   `Z⁻ ⊂ C`. A diagonal basis has positive entries, so the form is positive definite (`diag_pos_def`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GaiMua.Research.StandardConjectures.AlienHodgeNode1

open GaiMua.Base.Hilbert GaiMua.Research.StandardConjectures.AlienHodge
  GaiMua.Research.StandardConjectures.AlienHodgeII

/-! ## 1. The Levelt involution on the Beukers–Heckman lattice (kernel) -/

/-- The companion matrix of `(x + 1)⁵` (monodromy at `∞`, `α = (1/2)⁵`). -/
def A : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, -1; 1, 0, 0, 0, -5; 0, 1, 0, 0, -10; 0, 0, 1, 0, -10; 0, 0, 0, 1, -5]

/-- The companion matrix of `(x − 1)⁵` (monodromy at `0`, `β = 0⁵`). -/
def B : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 1; 1, 0, 0, 0, -5; 0, 1, 0, 0, 10; 0, 0, 1, 0, -10; 0, 0, 0, 1, 5]

/-- The Levelt intertwiner found by the engine (`gaimua.discover.ahmsym`): a signed anti-diagonal permutation. -/
def σH : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 1; 0, 0, 0, -1, 0; 0, 0, 1, 0, 0; 0, -1, 0, 0, 0; 1, 0, 0, 0, 0]

/-- The invariant form `256 · λS` of Beukers–Heckman. -/
def S : Matrix (Fin 5) (Fin 5) ℤ :=
  !![3, 0, -5, 0, 35; 0, 3, 0, -5, 0; -5, 0, 3, 0, -5; 0, -5, 0, 3, 0; 35, 0, -5, 0, 3]

theorem sigma_sq : σH * σH = 1 := by decide

/-- `σ A σ⁻¹ = −B⁻¹`. -/
theorem sigma_A : B * σH * A = -σH := by decide

/-- `σ B σ⁻¹ = −A⁻¹`. -/
theorem sigma_B : A * σH * B = -σH := by decide

theorem form_A : A.transpose * S * A = S := by decide

theorem form_B : B.transpose * S * B = S := by decide

/-- `σ` is an isometry of the invariant form. -/
theorem form_sigma : σH.transpose * S * σH = S := by decide

/-- A basis of the `+1`-eigenspace `S_B` (columns `e₃`, `e₄ − e₂`, `e₁ + e₅`). -/
def Eplus : Matrix (Fin 5) (Fin 3) ℤ := !![0, 0, 1; 0, -1, 0; 1, 0, 0; 0, 1, 0; 0, 0, 1]

/-- A basis of the `−1`-eigenspace `C_B` (columns `e₂ + e₄`, `e₅ − e₁`). -/
def Eminus : Matrix (Fin 5) (Fin 2) ℤ := !![0, -1; 1, 0; 0, 0; 1, 0; 0, 1]

theorem eplus_eigen : σH * Eplus = Eplus := by decide

theorem eminus_eigen : σH * Eminus = -Eminus := by decide

/-- The eigenspaces are orthogonal. -/
theorem eigen_orth : Eplus.transpose * S * Eminus = 0 := by decide

/-- The form on `C_B`: `diag(−4, −64)` (times `1/256`), i.e. `⟨−1, −1⟩` up to squares: negative definite. -/
theorem gram_minus : Eminus.transpose * S * Eminus = !![-4, 0; 0, -64] := by decide

/-- The form on `S_B` and its leading principal minors `3, 48, 2048`: positive definite (Sylvester). -/
theorem gram_plus : Eplus.transpose * S * Eplus = !![3, 0, -10; 0, 16, 0; -10, 0, 76] ∧
    (3 : ℤ) > 0 ∧ 3 * 16 - 0 * 0 > (0 : ℤ) ∧ (3 * (16 * 76 - 0 * 0) - 0 * (0 * 76 - 0 * (-10)) +
      (-10) * (0 * 0 - 16 * (-10)) : ℤ) = 2048 := by
  refine ⟨by decide, by norm_num, by norm_num, by norm_num⟩

/-! ## 2. The discriminant of a binary block with a proper similitude -/

/-- **The discriminant of a binary block.** If `F` is a proper similitude of the binary form `Q = [[p, r], [r, s]]`
with multiplier `μ` (`FᵀQF = μQ`, `det F = μ`), then `det Q · (4μ − (tr F)²) = k²`, where
`k = (QF)₁₂ − (QF)₂₁`. Hence `det Q ≡ −Δ` modulo squares, where `Δ = (tr F)² − 4μ` is the discriminant of the
characteristic polynomial. (Certificate found by the engine through a Gröbner basis.) -/
theorem disc_similitude {R : Type*} [CommRing R] (p r s a b c d m : R)
    (h1 : a ^ 2 * p + 2 * a * c * r + c ^ 2 * s = m * p)
    (h2 : a * b * p + (a * d + b * c) * r + c * d * s = m * r)
    (h3 : b ^ 2 * p + 2 * b * d * r + d ^ 2 * s = m * s)
    (h4 : a * d - b * c = m) :
    (p * s - r ^ 2) * (4 * m - (a + d) ^ 2) = ((p * b + r * d) - (r * a + s * c)) ^ 2 := by
  linear_combination (-s) * h1 + 2 * r * h2 - p * h3 + (2 * r ^ 2 - 2 * p * s) * h4

/-! ## 3. The crystalline input (Ogus, rank 2, σ₀ = 1) -/

/-- **The Tate module of a rank-2 supersingular K3 crystal** is `q · U` with `U` non-neutral. That is,
`⟨q u₂, q u₃⟩` with `−u₂u₃` a non-square modulo `q`, and its Hasse invariant is `−1`. -/
theorem ogus_rank2 (q : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) (u₂ u₃ : ℤ) (h₂ : ¬ (q : ℤ) ∣ u₂)
    (h₃ : ¬ (q : ℤ) ∣ u₃) (hns : ¬ IsSquare (((-u₂ * u₃ : ℤ)) : ZMod q)) :
    GaiMua.Attack.hilbert (q * u₂) (q * u₃) q = -1 := by
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  have nz : ∀ u : ℤ, ¬ (q : ℤ) ∣ u → u ≠ 0 := fun u hu h => hu (h ▸ dvd_zero _)
  have s1 : ∀ u : ℤ, ¬ (q : ℤ) ∣ u → GaiMua.Attack.splitP q ((q : ℤ) * u) = (1, u) := fun u hu => by
    have := splitP_of q hq.out (α := 1) hu
    simpa using this
  rw [hilbert_odd q hq2 _ _ (mul_ne_zero hq0 (nz _ h₂)) (mul_ne_zero hq0 (nz _ h₃))]
  unfold hOdd
  rw [s1 u₂ h₂, s1 u₃ h₃]
  simp only [one_mul, pow_one]
  have hm : legendreSym q (-u₂ * u₃) = -1 := (legendreSym.eq_neg_one_iff q).mpr hns
  rw [show (-u₂ * u₃) = (-1) * (u₂ * u₃) by ring, legendreSym.mul, legendreSym.mul,
    RSLTheory.leg_neg_one q hq2] at hm
  linarith [hm]

/-- At `q ≡ 3 (mod 4)` a non-neutral binary unit form has square discriminant: `−u₂u₃` non-square ⇒ `u₂u₃` square. -/
theorem unit_disc_square (q : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) (hq4 : q % 4 = 3) (u₂ u₃ : ℤ)
    (h₂ : ¬ (q : ℤ) ∣ u₂) (h₃ : ¬ (q : ℤ) ∣ u₃) (hns : ¬ IsSquare (((-u₂ * u₃ : ℤ)) : ZMod q)) :
    legendreSym q (u₂ * u₃) = 1 := by
  have hm : legendreSym q (-u₂ * u₃) = -1 := (legendreSym.eq_neg_one_iff q).mpr hns
  rw [show (-u₂ * u₃) = (-1) * (u₂ * u₃) by ring, legendreSym.mul, RSLTheory.leg_neg_one q hq2] at hm
  have hodd : (-1 : ℤ) ^ (q / 2) = -1 := by
    have : q / 2 = 2 * (q / 4) + 1 := by omega
    rw [this, pow_succ, pow_mul]; norm_num
  rw [hodd] at hm
  linarith

/-- `(r, x²y)_q = (r, y)_q`. -/
theorem hilbert_sq_right (q : ℕ) (hq : q.Prime) {r x y : ℤ} (hr : r ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    GaiMua.Attack.hilbert r (x * x * y) q = GaiMua.Attack.hilbert r y q := by
  rw [hilbert_comm, hilbert_mul_left q hq (mul_ne_zero hx hx) hy hr, hilbert_mul_left q hq hx hx hr,
    sign_sq (hilbert_pm x r q), one_mul, hilbert_comm]

/-- `(r, v)_q = 1` for a unit `v` that is a square modulo `q`. -/
theorem hilbert_unit_square (q : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) {r v : ℤ} (hr : r ≠ 0)
    (hv : ¬ (q : ℤ) ∣ v) (hsq : legendreSym q v = 1) : GaiMua.Attack.hilbert r v q = 1 := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ dvd_zero _)
  rw [hilbert_odd q hq2 _ _ hr hv0]
  unfold hOdd
  rw [splitP_unit q hq.out hv]
  simp [hsq]

/-- **The bridge from Ogus to the product formula.** If `r` is represented by the Tate module `⟨q u₂, q u₃⟩`, i.e.
`(r, −d)_q = ε` with `d = q² u₂u₃` (Serre, *A Course in Arithmetic*, Ch. IV, Cor. to Thm. 6), then
`(r, −1)_q = −1`. -/
theorem ogus_bridge (q : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) (hq4 : q % 4 = 3) (u₂ u₃ r : ℤ) (hr : r ≠ 0)
    (h₂ : ¬ (q : ℤ) ∣ u₂) (h₃ : ¬ (q : ℤ) ∣ u₃) (hns : ¬ IsSquare (((-u₂ * u₃ : ℤ)) : ZMod q))
    (hrep : GaiMua.Attack.hilbert r (-(q * q * (u₂ * u₃))) q = GaiMua.Attack.hilbert (q * u₂) (q * u₃) q) :
    GaiMua.Attack.hilbert r (-1) q = -1 := by
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  have nz : ∀ u : ℤ, ¬ (q : ℤ) ∣ u → u ≠ 0 := fun u hu h => hu (h ▸ dvd_zero _)
  have hu : ¬ (q : ℤ) ∣ u₂ * u₃ := by
    intro h
    rcases (Int.Prime.dvd_mul' hq.out h) with h' | h'
    · exact h₂ h'
    · exact h₃ h'
  rw [ogus_rank2 q hq2 u₂ u₃ h₂ h₃ hns] at hrep
  have e1 : -(q * q * (u₂ * u₃)) = (q : ℤ) * q * (-1 * (u₂ * u₃)) := by ring
  rw [e1, hilbert_sq_right q hq.out hr hq0 (mul_ne_zero (by norm_num) (nz _ hu)),
    hilbert_comm, hilbert_mul_left q hq.out (by norm_num) (nz _ hu) hr, hilbert_comm q (u₂ * u₃) r,
    hilbert_unit_square q hq2 hr hu (unit_disc_square q hq2 hq4 u₂ u₃ h₂ h₃ hns), mul_one,
    hilbert_comm q (-1) r] at hrep
  exact hrep

/-! ## 4. The two blocks -/

/-- **The line** (step 5): an algebraic class `x` of `L` whose product with `u > 0` is a square modulo every large
prime is positive. -/
theorem line_pos (x u : ℚ) (hx : x ≠ 0) (hu : 0 < u) (N : ℕ)
    (h : ∀ ℓ : ℕ, N < ℓ → ℓ.Prime → IsSquare ((SpinorTate.localInt (x * u) : ZMod ℓ))) : 0 < x :=
  SpinorTate.sign_by_square_class x u hx hu N h

/-- **The CM block** (step 6): an algebraic class `r` of `C` with `(r, −1)_ℓ = (−c, −1)_ℓ` at the primes `ℓ ≠ q` of
`S`, and `(r, −1)_q = −1`, is positive, if `c > 0` and `q ∤ c`. -/
theorem cm_block_pos {r c : ℤ} (hr : r ≠ 0) (hc : 0 < c) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) {S : Finset ℕ}
    (hqS : q ∈ S) (hS1 : Good S r (-1)) (hS2 : Good S (-c) (-1)) (hqc : ¬ (q : ℤ) ∣ c)
    (hl : ∀ ℓ ∈ S, ℓ ≠ q → GaiMua.Attack.hilbert r (-1) ℓ = GaiMua.Attack.hilbert (-c) (-1) ℓ)
    (hrq : GaiMua.Attack.hilbert r (-1) q = -1) : 0 < r := by
  have pf1 := product_formula hr (by norm_num : (-1 : ℤ) ≠ 0) hS1
  have pf2 := product_formula (neg_ne_zero.mpr hc.ne') (by norm_num : (-1 : ℤ) ≠ 0) hS2
  unfold prodS at pf1 pf2
  have hinf2 : hInf (-c) (-1) = -1 := by unfold hInf; simp [hc]
  rw [hinf2] at pf2
  have hcq : GaiMua.Attack.hilbert (-c) (-1) q = 1 :=
    hilbert_trivial q hq hq2 (fun h => hqc (by simpa using h)) (not_dvd_neg_one q hq)
  have e2 : ∏ p ∈ S.erase q, GaiMua.Attack.hilbert (-c) (-1) p = -1 := by
    rw [← Finset.mul_prod_erase S _ hqS, hcq, one_mul] at pf2
    linarith
  have e1 : ∏ p ∈ S, GaiMua.Attack.hilbert r (-1) p = 1 := by
    rw [← Finset.mul_prod_erase S _ hqS, hrq,
      Finset.prod_congr rfl fun ℓ hℓ => hl ℓ (Finset.mem_of_mem_erase hℓ) (Finset.ne_of_mem_erase hℓ), e2]
    norm_num
  rw [e1, mul_one] at pf1
  unfold hInf at pf1
  by_contra hneg
  have : r < 0 := lt_of_le_of_ne (not_lt.mp hneg) hr
  simp [this] at pf1

/-! ## 5. The Hodge standard conjecture on the summand (step 7) -/

/-- A diagonal rational form with positive entries is positive definite. -/
theorem diag_pos_def {n : ℕ} (d : Fin n → ℚ) (hd : ∀ i, 0 < d i) :
    ∀ y : Fin n → ℚ, y ≠ 0 → 0 < ∑ i, d i * y i ^ 2 := by
  intro y hy
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (funext h)
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ d j * y j ^ 2 := fun j _ =>
    mul_nonneg (hd j).le (sq_nonneg _)
  calc (0 : ℚ) < d i * y i ^ 2 := mul_pos (hd i) (by positivity)
    _ ≤ ∑ j, d j * y j ^ 2 := Finset.single_le_sum hnn (Finset.mem_univ i)

/-- **Node 1.** Take the algebraic classes of the hypergeometric summand of `H⁴(X_{−1} ⊗ F̄_q)` in a σ-adapted
diagonal basis: values `x` in `L` (σ = +1) and `r` in `C` (σ = −1). If the local hypotheses of steps 3–4 hold, then
every value is positive, and the intersection form on the algebraic classes is positive definite. -/
theorem node1_hr {c : ℤ} (hc : 0 < c) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqc : ¬ (q : ℤ) ∣ c)
    (Zp : List ℚ) (Zm : List ℤ)
    (hp : ∀ x ∈ Zp, x ≠ 0 ∧ ∃ u : ℚ, 0 < u ∧ ∃ N : ℕ, ∀ ℓ : ℕ, N < ℓ → ℓ.Prime →
      IsSquare ((SpinorTate.localInt (x * u) : ZMod ℓ)))
    (hm : ∀ r ∈ Zm, r ≠ 0 ∧ ∃ S : Finset ℕ, q ∈ S ∧ Good S r (-1) ∧ Good S (-c) (-1) ∧
      (∀ ℓ ∈ S, ℓ ≠ q → GaiMua.Attack.hilbert r (-1) ℓ = GaiMua.Attack.hilbert (-c) (-1) ℓ) ∧
      GaiMua.Attack.hilbert r (-1) q = -1) :
    (∀ x ∈ Zp, 0 < x) ∧ (∀ r ∈ Zm, 0 < r) ∧
      ∀ (n : ℕ) (d : Fin n → ℚ), (∀ i, d i ∈ Zp ∨ ∃ r ∈ Zm, d i = r) →
        ∀ y : Fin n → ℚ, y ≠ 0 → 0 < ∑ i, d i * y i ^ 2 := by
  have h1 : ∀ x ∈ Zp, 0 < x := fun x hx => by
    obtain ⟨h0, u, hu, N, hN⟩ := hp x hx
    exact line_pos x u h0 hu N hN
  have h2 : ∀ r ∈ Zm, 0 < r := fun r hr => by
    obtain ⟨h0, S, hqS, g1, g2, hl, hrq⟩ := hm r hr
    exact cm_block_pos h0 hc hq hq2 hqS g1 g2 hqc hl hrq
  refine ⟨h1, h2, fun n d hd => diag_pos_def d fun i => ?_⟩
  rcases hd i with h | ⟨r, hr, he⟩
  · exact h1 _ h
  · rw [he]; exact_mod_cast h2 r hr

/-! ## Nonempty instances -/

/-- `cm_block_pos` at `q = 7`, `c = 1`, `r = 7` (a class of `C` represented by `⟨7, 7⟩`, the Tate module `7 · ⟨1, 1⟩`;
`−1` is a non-square mod 7): `S = {2, 7}`. -/
theorem cm_nonvacuous : GaiMua.Attack.hilbert 7 (-1) 2 = GaiMua.Attack.hilbert (-1) (-1) 2 ∧
    GaiMua.Attack.hilbert 7 (-1) 7 = -1 := by decide

end GaiMua.Research.StandardConjectures.AlienHodgeNode1
