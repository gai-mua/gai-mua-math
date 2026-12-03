import GaiMua.Research.StandardConjectures.AlienHodgeNode1

/-!
# Alien Hodge Motives — the fixed-point worlds (plan v20.4, D88)

`AlienHodgeNode1` closes the chain for one world, `H((1/2)⁵; 0⁵ | −1)`, whose CM block is `⟨−1, −1⟩`. Here the chain is
stated for **any** fixed-point world. The data are a hypergeometric datum with `β ≡ α + 1/2` (the symmetry
`t ↦ 1/t`), its Levelt involution, and a rank-2 eigenspace `C_B ≅ ⟨a, b⟩` (`a, b < 0`). The CM field of `C` is
`ℚ(√−ab)`, and its walls are the good primes `q` inert in that field, i.e. those where `−ab` is not a square modulo `q`.

The engine's scan (`gaimua.discover.ahmsym.symmetric_scan`) found three such worlds of rank 5 and Hodge type
`(1,1,1,1,1)`:

| world | `α` | `β` | `S_B` minors | `C_B` | CM field | walls (data) |
|---|---|---|---|---|---|---|
| `H2` | `(1/2)⁵` | `0⁵` | `3, 48, 2048` | `diag(−4, −64)` | `ℚ(i)` | `q ≡ 3 (4)` |
| `S33` | `1/3,1/3,1/2,2/3,2/3` | `0,1/6,1/6,5/6,5/6` | `4, 72, 648` | `diag(−2, −18)` | `ℚ(i)` | `q ≡ 3 (4)`: 7, 19, 31, 43 |
| `S3` | `1/3,1/2,1/2,1/2,2/3` | `0,0,0,1/6,5/6` | `5, 120, 3456` | `diag(−4, −48)` | `ℚ(√−3)` | `q ≡ 2 (3)`: 5, 11 |

**The predicted residue classes of the walls match the Frobenius data.** For `S33` (`ab ≡ 1`) the walls are at
`q ≡ 3 (mod 4)`; for `S3` (`ab ≡ 3`) they are at `q ≡ 2 (mod 3)`. This is checked by exact characteristic
polynomials (`tools/m5_hgmgen.py`). The data also show that `S3` has no wall at any prime `q ≡ 1 (mod 6)` up to 199.

* `cm_block_pos_ab` — **the CM block in general.** For `a, b < 0`, an algebraic class `r` of `C` is positive if it
  is locally represented by `⟨a, b⟩` at every `ℓ ≠ q` of `S`, i.e. `(r, −ab)_ℓ = (a, b)_ℓ` (Serre IV.6 corollary),
  and if `(r, −ab)_q = −1`. This needs `q ∤ ab`.
* `ogus_bridge_ab` — `(r, −ab)_q = −1` whenever `r` is represented by the Tate module `⟨q u₂, q u₃⟩`
  (Ogus: non-neutral, `−u₂u₃` a non-square modulo `q`) and the discriminants agree modulo squares at `q`
  (`u₂u₃ · ab` a unit square).
* `world_hr` — **the fixed-point theorem for a world**: algebraic classes of the line and of `C`, in a σ-adapted
  diagonal basis, give a positive definite form.
* the Levelt involutions of `S33` and `S3` (kernel): the same signed anti-diagonal matrix `σ_H`, with their
  Beukers–Heckman generators, invariant forms, eigenspaces and Gram matrices.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GaiMua.Research.StandardConjectures.AlienHodgeWorlds

open GaiMua.Base.Hilbert GaiMua.Research.StandardConjectures.AlienHodge
  GaiMua.Research.StandardConjectures.AlienHodgeII GaiMua.Research.StandardConjectures.AlienHodgeNode1

/-! ## The CM block in general -/

/-- `(a, b)_q = 1` for units `a`, `b` at an odd prime. -/
theorem hilbert_units (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) {a b : ℤ} (ha : ¬ (q : ℤ) ∣ a)
    (hb : ¬ (q : ℤ) ∣ b) : GaiMua.Attack.hilbert a b q = 1 := hilbert_trivial q hq hq2 ha hb

/-- **The CM block, general form.** -/
theorem cm_block_pos_ab {r a b : ℤ} (hr : r ≠ 0) (ha : a < 0) (hb : b < 0) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {S : Finset ℕ} (hqS : q ∈ S) (hS1 : Good S r (-(a * b))) (hS2 : Good S a b) (hqa : ¬ (q : ℤ) ∣ a)
    (hqb : ¬ (q : ℤ) ∣ b)
    (hl : ∀ ℓ ∈ S, ℓ ≠ q → GaiMua.Attack.hilbert r (-(a * b)) ℓ = GaiMua.Attack.hilbert a b ℓ)
    (hrq : GaiMua.Attack.hilbert r (-(a * b)) q = -1) : 0 < r := by
  have hab : a * b ≠ 0 := mul_ne_zero ha.ne hb.ne
  have pf1 := product_formula hr (neg_ne_zero.mpr hab) hS1
  have pf2 := product_formula ha.ne hb.ne hS2
  unfold prodS at pf1 pf2
  have hinf2 : hInf a b = -1 := by unfold hInf; simp [ha, hb]
  rw [hinf2] at pf2
  have hq1 : GaiMua.Attack.hilbert a b q = 1 := hilbert_units q hq hq2 hqa hqb
  have e2 : ∏ p ∈ S.erase q, GaiMua.Attack.hilbert a b p = -1 := by
    rw [← Finset.mul_prod_erase S _ hqS, hq1, one_mul] at pf2
    linarith
  have e1 : ∏ p ∈ S, GaiMua.Attack.hilbert r (-(a * b)) p = 1 := by
    rw [← Finset.mul_prod_erase S _ hqS, hrq,
      Finset.prod_congr rfl fun ℓ hℓ => hl ℓ (Finset.mem_of_mem_erase hℓ) (Finset.ne_of_mem_erase hℓ), e2]
    norm_num
  rw [e1, mul_one] at pf1
  have hpos : 0 < a * b := mul_pos_of_neg_of_neg ha hb
  unfold hInf at pf1
  by_contra hneg
  have : r < 0 := lt_of_le_of_ne (not_lt.mp hneg) hr
  simp [this] at pf1
  linarith

/-- **The bridge from Ogus, general form.** -/
theorem ogus_bridge_ab (q : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) (u₂ u₃ a b r : ℤ) (hr : r ≠ 0)
    (h₂ : ¬ (q : ℤ) ∣ u₂) (h₃ : ¬ (q : ℤ) ∣ u₃) (hns : ¬ IsSquare (((-u₂ * u₃ : ℤ)) : ZMod q))
    (hqab : ¬ (q : ℤ) ∣ a * b) (hdisc : legendreSym q (u₂ * u₃ * (a * b)) = 1)
    (hrep : GaiMua.Attack.hilbert r (-(q * q * (u₂ * u₃))) q = GaiMua.Attack.hilbert (q * u₂) (q * u₃) q) :
    GaiMua.Attack.hilbert r (-(a * b)) q = -1 := by
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  have nz : ∀ u : ℤ, ¬ (q : ℤ) ∣ u → u ≠ 0 := fun u hu h => hu (h ▸ dvd_zero _)
  have hu : ¬ (q : ℤ) ∣ u₂ * u₃ := by
    intro h
    rcases (Int.Prime.dvd_mul' hq.out h) with h' | h'
    · exact h₂ h'
    · exact h₃ h'
  have huab : ¬ (q : ℤ) ∣ u₂ * u₃ * (a * b) := by
    intro h
    rcases (Int.Prime.dvd_mul' hq.out h) with h' | h'
    · exact hu h'
    · exact hqab h'
  rw [ogus_rank2 q hq2 u₂ u₃ h₂ h₃ hns] at hrep
  have e1 : -(q * q * (u₂ * u₃)) = (q : ℤ) * q * (-(u₂ * u₃)) := by ring
  rw [e1, hilbert_sq_right q hq.out hr hq0 (neg_ne_zero.mpr (nz _ hu))] at hrep
  -- (r, −ab)_q (r, −u₂u₃)_q = (r, u₂u₃ ab)_q = 1
  have hm : GaiMua.Attack.hilbert r (-(a * b)) q * GaiMua.Attack.hilbert r (-(u₂ * u₃)) q = 1 := by
    rw [hilbert_comm q r (-(a * b)), hilbert_comm q r (-(u₂ * u₃)),
      ← hilbert_mul_left q hq.out (neg_ne_zero.mpr (nz _ hqab)) (neg_ne_zero.mpr (nz _ hu)) hr,
      show -(a * b) * -(u₂ * u₃) = u₂ * u₃ * (a * b) by ring, hilbert_comm q _ r]
    exact hilbert_unit_square q hq2 hr huab hdisc
  rw [hrep, mul_neg, mul_one] at hm
  linarith

/-- **The fixed-point theorem for a world.** Values `x` (line) and `r` (CM block `⟨a, b⟩`, `a, b < 0`) of the
algebraic classes in a σ-adapted diagonal basis: under the local hypotheses, every value is positive and the
intersection form is positive definite. -/
theorem world_hr {a b : ℤ} (ha : a < 0) (hb : b < 0) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hqa : ¬ (q : ℤ) ∣ a) (hqb : ¬ (q : ℤ) ∣ b) (Zp : List ℚ) (Zm : List ℤ)
    (hp : ∀ x ∈ Zp, x ≠ 0 ∧ ∃ u : ℚ, 0 < u ∧ ∃ N : ℕ, ∀ ℓ : ℕ, N < ℓ → ℓ.Prime →
      IsSquare ((SpinorTate.localInt (x * u) : ZMod ℓ)))
    (hm : ∀ r ∈ Zm, r ≠ 0 ∧ ∃ S : Finset ℕ, q ∈ S ∧ Good S r (-(a * b)) ∧ Good S a b ∧
      (∀ ℓ ∈ S, ℓ ≠ q → GaiMua.Attack.hilbert r (-(a * b)) ℓ = GaiMua.Attack.hilbert a b ℓ) ∧
      GaiMua.Attack.hilbert r (-(a * b)) q = -1) :
    (∀ x ∈ Zp, 0 < x) ∧ (∀ r ∈ Zm, 0 < r) ∧
      ∀ (n : ℕ) (d : Fin n → ℚ), (∀ i, d i ∈ Zp ∨ ∃ r ∈ Zm, d i = r) →
        ∀ y : Fin n → ℚ, y ≠ 0 → 0 < ∑ i, d i * y i ^ 2 := by
  have h1 : ∀ x ∈ Zp, 0 < x := fun x hx => by
    obtain ⟨h0, u, hu, N, hN⟩ := hp x hx
    exact line_pos x u h0 hu N hN
  have h2 : ∀ r ∈ Zm, 0 < r := fun r hr => by
    obtain ⟨h0, S, hqS, g1, g2, hl, hrq⟩ := hm r hr
    exact cm_block_pos_ab h0 ha hb hq hq2 hqS g1 g2 hqa hqb hl hrq
  refine ⟨h1, h2, fun n d hd => diag_pos_def d fun i => ?_⟩
  rcases hd i with h | ⟨r, hr, he⟩
  · exact h1 _ h
  · rw [he]; exact_mod_cast h2 r hr

/-! ## The world `S33` (kernel) -/

namespace S33

def A : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, -1; 1, 0, 0, 0, -3; 0, 1, 0, 0, -5; 0, 0, 1, 0, -5; 0, 0, 0, 1, -3]
def B : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 1; 1, 0, 0, 0, -3; 0, 1, 0, 0, 5; 0, 0, 1, 0, -5; 0, 0, 0, 1, 3]
def S : Matrix (Fin 5) (Fin 5) ℤ :=
  !![4, 0, -5, 0, 13; 0, 4, 0, -5, 0; -5, 0, 4, 0, -5; 0, -5, 0, 4, 0; 13, 0, -5, 0, 4]

theorem sigma_sq : σH * σH = 1 := AlienHodgeNode1.sigma_sq
theorem sigma_A : B * σH * A = -σH := by decide
theorem sigma_B : A * σH * B = -σH := by decide
theorem form_A : A.transpose * S * A = S := by decide
theorem form_B : B.transpose * S * B = S := by decide
theorem form_sigma : σH.transpose * S * σH = S := by decide
theorem eigen_orth : Eplus.transpose * S * Eminus = 0 := by decide
theorem gram_minus : Eminus.transpose * S * Eminus = !![-2, 0; 0, -18] := by decide
theorem gram_plus : Eplus.transpose * S * Eplus = !![4, 0, -10; 0, 18, 0; -10, 0, 34] := by decide

end S33

/-! ## The world `S3` (kernel) -/

namespace S3

def A : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, -1; 1, 0, 0, 0, -4; 0, 1, 0, 0, -7; 0, 0, 1, 0, -7; 0, 0, 0, 1, -4]
def B : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 1; 1, 0, 0, 0, -4; 0, 1, 0, 0, 7; 0, 0, 1, 0, -7; 0, 0, 0, 1, 4]
def S : Matrix (Fin 5) (Fin 5) ℤ :=
  !![5, 0, -7, 0, 29; 0, 5, 0, -7, 0; -7, 0, 5, 0, -7; 0, -7, 0, 5, 0; 29, 0, -7, 0, 5]

theorem sigma_A : B * σH * A = -σH := by decide
theorem sigma_B : A * σH * B = -σH := by decide
theorem form_A : A.transpose * S * A = S := by decide
theorem form_B : B.transpose * S * B = S := by decide
theorem form_sigma : σH.transpose * S * σH = S := by decide
theorem eigen_orth : Eplus.transpose * S * Eminus = 0 := by decide
theorem gram_minus : Eminus.transpose * S * Eminus = !![-4, 0; 0, -48] := by decide
theorem gram_plus : Eplus.transpose * S * Eplus = !![5, 0, -14; 0, 24, 0; -14, 0, 68] := by decide

end S3

/-! ## Positivity of the `S_B` blocks (Sylvester minors) -/

theorem minors : (4 : ℤ) > 0 ∧ (4 * 18 : ℤ) > 0 ∧
    (4 * (18 * 34 - 0) - 0 + (-10) * (0 - 18 * (-10)) : ℤ) = 648 ∧
    (5 : ℤ) > 0 ∧ (5 * 24 : ℤ) > 0 ∧ (5 * (24 * 68 - 0) - 0 + (-14) * (0 - 24 * (-14)) : ℤ) = 3456 := by
  norm_num

/-! ## Wall certificates: the CM block's local symbol at `q` is `−1` for a represented class -/

/-- `S33` at `q = 7`: `C_B ≅ ⟨−2, −18⟩`; the class `r = 7` (in `7·⟨1, 1⟩`, with `−1` a non-square mod 7) has
`(7, −36)_7 = −1`, and `(7, −36)_2 = (−2, −18)_2`. -/
theorem s33_q7 : GaiMua.Attack.hilbert 7 (-36) 7 = -1 ∧
    GaiMua.Attack.hilbert 7 (-36) 2 = GaiMua.Attack.hilbert (-2) (-18) 2 ∧
    GaiMua.Attack.hilbert 7 (-36) 3 = GaiMua.Attack.hilbert (-2) (-18) 3 := by decide

/-- `S3` at `q = 5`: `C_B ≅ ⟨−4, −48⟩`; the class `r = 5` (in `5·⟨1, 3⟩`, with `−3` a non-square mod 5) has
`(5, −192)_5 = −1`, and agrees with `(−4, −48)` at `2` and `3`. -/
theorem s3_q5 : GaiMua.Attack.hilbert 5 (-192) 5 = -1 ∧
    GaiMua.Attack.hilbert 5 (-192) 2 = GaiMua.Attack.hilbert (-4) (-48) 2 ∧
    GaiMua.Attack.hilbert 5 (-192) 3 = GaiMua.Attack.hilbert (-4) (-48) 3 := by decide

/-- `S3` at `q = 11`. -/
theorem s3_q11 : GaiMua.Attack.hilbert 11 (-192) 11 = -1 ∧
    GaiMua.Attack.hilbert 11 (-192) 2 = GaiMua.Attack.hilbert (-4) (-48) 2 ∧
    GaiMua.Attack.hilbert 11 (-192) 3 = GaiMua.Attack.hilbert (-4) (-48) 3 := by decide

end GaiMua.Research.StandardConjectures.AlienHodgeWorlds
