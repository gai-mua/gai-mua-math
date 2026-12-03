module

public import GaiMua.Core.Attack.Certified
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Data.Nat.Factorization.Induction

/-!
# The Hilbert symbol over ℚ and its product formula, aligned with Mathlib (M4-9, the M5 base; rung R-5)

The local-invariant checker of ring R1 (`GaiMua.Attack.hilbert`) computes the Hilbert symbol of nonzero integers by
Serre's formulas (*A Course in Arithmetic*, Ch. III, Thm. 1), with the Legendre symbol by Euler's criterion. This
module proves what those functions are, against Mathlib:

* `splitP_spec`, `split_unique` — `splitP p a = (α, u)` is the factorization `a = p^α u` with `p ∤ u`;
* `legendre_eq` — the checker's Legendre symbol is Mathlib's `legendreSym` on units;
* `hilbert_odd`, `hilbert_two` — the symbol as a product of character powers: `(−1)^{αβ(p−1)/2} (u/p)^β (v/p)^α` at an
  odd prime, `χ₄(u)^{ε(v)} χ₈(v)^α χ₈(u)^β` at 2;
* `hilbert_mul_left`, `hilbert_comm` — multiplicativity in each argument and symmetry, at every prime;
* `product_formula` — for nonzero integers `a`, `b` and every finite set `S` of primes containing 2 and the primes
  dividing `a b`, `(a, b)_∞ ∏_{p ∈ S} (a, b)_p = 1`, from Mathlib's quadratic reciprocity and its two supplements.

The determination theorem of rank 2 (R-5) follows from the product formula: `rank2_determined`.
-/

@[expose] public section

namespace GaiMua.Base.Hilbert

open GaiMua.Attack ZMod

/-! ## The factorization `a = p^α u` -/

theorem splitFuel_eq (p : ℕ) : ∀ (fuel : ℕ) (a : ℤ), a = (p : ℤ) ^ (splitFuel p fuel a).1 * (splitFuel p fuel a).2
  | 0, a => by simp [splitFuel]
  | fuel + 1, a => by
    unfold splitFuel
    split
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
      have hd : (p : ℤ) ∣ a := Int.dvd_of_emod_eq_zero hc.2
      have ih := splitFuel_eq p fuel (a / p)
      generalize splitFuel p fuel (a / ↑p) = r at ih ⊢
      calc a = (p : ℤ) * (a / p) := (Int.mul_ediv_cancel' hd).symm
        _ = (p : ℤ) * ((p : ℤ) ^ r.1 * r.2) := by rw [← ih]
        _ = _ := by simp only [pow_succ]; ring
    · simp

theorem splitFuel_ndvd (p : ℕ) (hp : 2 ≤ p) :
    ∀ (fuel : ℕ) (a : ℤ), a ≠ 0 → a.natAbs ≤ fuel → ¬ (p : ℤ) ∣ (splitFuel p fuel a).2
  | 0, a, ha, hf => by omega
  | fuel + 1, a, ha, hf => by
    unfold splitFuel
    split
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
      have hd : (p : ℤ) ∣ a := Int.dvd_of_emod_eq_zero hc.2
      obtain ⟨c, rfl⟩ := hd
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
      have hc0 : c ≠ 0 := by rintro rfl; simp at ha
      rw [Int.mul_ediv_cancel_left c hp0]
      apply splitFuel_ndvd p hp fuel c hc0
      have h1 : (↑p * c).natAbs = p * c.natAbs := by simp [Int.natAbs_mul]
      have h2 : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc0
      rw [h1] at hf
      nlinarith
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_and] at hc
      intro hd
      exact hc ha (Int.emod_eq_zero_of_dvd (by simpa using hd))

/-- **The factorization.** -/
theorem splitP_spec (p : ℕ) (hp : 2 ≤ p) (a : ℤ) (ha : a ≠ 0) :
    a = (p : ℤ) ^ (splitP p a).1 * (splitP p a).2 ∧ ¬ (p : ℤ) ∣ (splitP p a).2 :=
  ⟨splitFuel_eq p _ a, splitFuel_ndvd p hp _ a ha le_rfl⟩

/-- **The factorization is unique.** -/
theorem split_unique (p : ℕ) (hp : p.Prime) {α β : ℕ} {u v : ℤ} (hu : ¬ (p : ℤ) ∣ u) (hv : ¬ (p : ℤ) ∣ v)
    (h : (p : ℤ) ^ α * u = (p : ℤ) ^ β * v) : α = β ∧ u = v := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases lt_trichotomy α β with hab | rfl | hab
  · exfalso
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [show (p : ℤ) ^ (α + k + 1) * v = (p : ℤ) ^ α * ((p : ℤ) * ((p : ℤ) ^ k * v)) by ring] at h
    have := mul_left_cancel₀ (pow_ne_zero α hp0) h
    exact hu ⟨_, this⟩
  · exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero α hp0) h⟩
  · exfalso
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [show (p : ℤ) ^ (β + k + 1) * u = (p : ℤ) ^ β * ((p : ℤ) * ((p : ℤ) ^ k * u)) by ring] at h
    have := mul_left_cancel₀ (pow_ne_zero β hp0) h
    exact hv ⟨_, this.symm⟩

theorem splitP_of (p : ℕ) (hp : p.Prime) {α : ℕ} {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    splitP p ((p : ℤ) ^ α * u) = (α, u) := by
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (dvd_zero _)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ha : (p : ℤ) ^ α * u ≠ 0 := mul_ne_zero (pow_ne_zero _ hp0) hu0
  obtain ⟨e, nd⟩ := splitP_spec p hp.two_le _ ha
  obtain ⟨h1, h2⟩ := split_unique p hp hu nd e
  exact Prod.ext h1.symm h2.symm

theorem splitP_mul (p : ℕ) (hp : p.Prime) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    splitP p (a * b) = ((splitP p a).1 + (splitP p b).1, (splitP p a).2 * (splitP p b).2) := by
  obtain ⟨ea, na⟩ := splitP_spec p hp.two_le a ha
  obtain ⟨eb, nb⟩ := splitP_spec p hp.two_le b hb
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hn : ¬ (p : ℤ) ∣ (splitP p a).2 * (splitP p b).2 := fun h => (hpr.dvd_or_dvd h).elim na nb
  have : a * b = (p : ℤ) ^ ((splitP p a).1 + (splitP p b).1) * ((splitP p a).2 * (splitP p b).2) := by
    conv_lhs => rw [ea, eb]
    ring
  rw [this, splitP_of p hp hn]

/-! ## The Legendre symbol -/

theorem odd_of_ne_two (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) : p % 2 = 1 := by
  rcases hp.out.eq_two_or_odd with h | h
  · exact absurd h hp2
  · exact h

/-- **Euler's criterion, as the checker computes it, is Mathlib's Legendre symbol.** -/
theorem legendre_eq (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) :
    legendre u p = legendreSym p u := by
  have hodd := odd_of_ne_two p hp2
  have he : (p - 1) / 2 = p / 2 := by omega
  have hu0 : (u : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hx : (((u % (p : ℤ)).toNat : ℕ) : ZMod p) = (u : ZMod p) := by
    have hnn : 0 ≤ u % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.out.ne_zero)
    have : (((u % (p : ℤ)).toNat : ℕ) : ℤ) = u % p := Int.toNat_of_nonneg hnn
    rw [← Int.cast_natCast, this, ZMod.intCast_mod]
  have h1 : 1 % p = 1 := Nat.one_mod_eq_one.mpr hp.out.one_lt.ne'
  have key : ((u % (p : ℤ)).toNat ^ ((p - 1) / 2)) % p = 1 ↔ (u : ZMod p) ^ (p / 2) = 1 := by
    rw [he, ← hx]
    constructor
    · intro h
      have : ((((u % (p : ℤ)).toNat ^ (p / 2) : ℕ)) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        rw [ZMod.natCast_eq_natCast_iff', h, h1]
      simpa using this
    · intro h
      have : ((((u % (p : ℤ)).toNat ^ (p / 2) : ℕ)) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
      rwa [ZMod.natCast_eq_natCast_iff', h1] at this
  have hle := legendreSym.eq_pow p u
  unfold legendre
  rcases legendreSym.eq_one_or_neg_one p hu0 with h | h
  · rw [h] at hle ⊢
    have : (u : ZMod p) ^ (p / 2) = 1 := by rw [← hle]; simp
    simp [key.mpr this]
  · rw [h] at hle ⊢
    have h3 : Fact (2 < p) := ⟨by have := hp.out.two_le; omega⟩
    have : ¬ ((u % (p : ℤ)).toNat ^ ((p - 1) / 2)) % p = 1 := by
      rw [key, ← hle]
      push_cast
      exact ZMod.neg_one_ne_one
    simp [this]

/-! ## The symbol as a product of character powers -/

/-- `s^n` for `s² = 1` depends only on the parity of `n`. -/
theorem pow_of_sq_one {s : ℤ} (hs : s * s = 1) (n : ℕ) : s ^ n = if n % 2 = 1 then s else 1 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, pow_mul, sq, hs, one_pow]; simp
  · rw [pow_succ, pow_mul, sq, hs, one_pow, one_mul]; simp [Nat.add_mod]

theorem neg_one_pow_mul3 (a b c : ℕ) :
    (-1 : ℤ) ^ (a * b * c) = if a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 then -1 else 1 := by
  have h : (a * b * c) % 2 = 1 ↔ (a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1) := by
    simp only [← Nat.odd_iff, Nat.odd_mul, and_assoc]
  rw [pow_of_sq_one (by norm_num : (-1 : ℤ) * -1 = 1)]
  by_cases h' : (a * b * c) % 2 = 1
  · simp only [h', h.mp h', and_self, ↓reduceIte]
  · have hn : ¬ (a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1) := fun hh => h' (h.mpr hh)
    simp only [h', hn, ↓reduceIte]

/-- The value of `(a, b)_p` at an odd prime, as character powers. -/
noncomputable def hOdd (a b : ℤ) (p : ℕ) [Fact p.Prime] : ℤ :=
  (-1) ^ ((splitP p a).1 * (splitP p b).1 * (p / 2)) * legendreSym p (splitP p a).2 ^ (splitP p b).1 *
    legendreSym p (splitP p b).2 ^ (splitP p a).1

theorem legendreSym_sq (p : ℕ) [Fact p.Prime] {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    legendreSym p u * legendreSym p u = 1 := by
  have hu0 : (u : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rcases legendreSym.eq_one_or_neg_one p hu0 with h | h <;> rw [h] <;> norm_num

theorem sgn_eq (b : Bool) : sgn b = if b = true then -1 else 1 := rfl

/-- **The checker's symbol at an odd prime is the character form.** -/
theorem hilbert_odd (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbert a b p = hOdd a b p := by
  obtain ⟨_, na⟩ := splitP_spec p hp.out.two_le a ha
  obtain ⟨_, nb⟩ := splitP_spec p hp.out.two_le b hb
  have hodd : (p - 1) / 2 = p / 2 := by have := odd_of_ne_two p hp2; omega
  rcases hA : splitP p a with ⟨α, u⟩
  rcases hB : splitP p b with ⟨β, v⟩
  rw [hA] at na
  rw [hB] at nb
  simp only at na nb
  have hp2' : ¬ (p == 2) = true := by simpa using hp2
  unfold hilbert hOdd
  rw [hA, hB]
  dsimp only
  split
  · rename_i h; exact absurd h hp2'
  rw [neg_one_pow_mul3, pow_of_sq_one (legendreSym_sq p na), pow_of_sq_one (legendreSym_sq p nb),
    legendre_eq p hp2 _ na, legendre_eq p hp2 _ nb, hodd, sgn_eq]
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- `ε(u) = 1` exactly when `u ≡ 3 (mod 4)`. -/
def epsN (u : ℤ) : ℕ := if u % 4 = 3 then 1 else 0

/-- The value of `(a, b)_2`, as character powers. -/
def hTwo (a b : ℤ) : ℤ :=
  χ₄ (splitP 2 a).2 ^ epsN (splitP 2 b).2 * χ₈ (splitP 2 b).2 ^ (splitP 2 a).1 * χ₈ (splitP 2 a).2 ^ (splitP 2 b).1

theorem χ₄_odd {u : ℤ} (hu : ¬ (2 : ℤ) ∣ u) : χ₄ u = if u % 4 = 3 then -1 else 1 := by
  rw [ZMod.χ₄_int_eq_if_mod_four]
  have h2 : u % 2 = 1 := by omega
  have : u % 4 = 1 ∨ u % 4 = 3 := by omega
  rcases this with h | h <;> simp [h, h2]

theorem χ₈_odd {u : ℤ} (hu : ¬ (2 : ℤ) ∣ u) : χ₈ u = if u % 8 = 3 ∨ u % 8 = 5 then -1 else 1 := by
  rw [ZMod.χ₈_int_eq_if_mod_eight]
  have h2 : u % 2 = 1 := by omega
  have : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
  rcases this with h | h | h | h <;> simp [h, h2]

theorem χ₄_sq {u : ℤ} (hu : ¬ (2 : ℤ) ∣ u) : χ₄ u * χ₄ u = 1 := by
  rw [χ₄_odd hu]; split_ifs <;> norm_num

theorem χ₈_sq {u : ℤ} (hu : ¬ (2 : ℤ) ∣ u) : χ₈ u * χ₈ u = 1 := by
  rw [χ₈_odd hu]; split_ifs <;> norm_num

/-- **The checker's symbol at 2 is the character form.** -/
theorem hilbert_two (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) : hilbert a b 2 = hTwo a b := by
  obtain ⟨_, na⟩ := splitP_spec 2 le_rfl a ha
  obtain ⟨_, nb⟩ := splitP_spec 2 le_rfl b hb
  rcases hA : splitP 2 a with ⟨α, u⟩
  rcases hB : splitP 2 b with ⟨β, v⟩
  rw [hA] at na
  rw [hB] at nb
  simp only at na nb
  simp only [hilbert, hTwo, hA, hB, beq_self_eq_true, ↓reduceIte]
  rw [pow_of_sq_one (χ₄_sq na), pow_of_sq_one (χ₈_sq nb), pow_of_sq_one (χ₈_sq na), χ₄_odd na, χ₈_odd nb,
    χ₈_odd na, sgn_eq]
  simp only [eps, omega, epsN]
  have hu4 : u % 4 = 1 ∨ u % 4 = 3 := by omega
  have hv4 : v % 4 = 1 ∨ v % 4 = 3 := by omega
  have hu8 : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
  have hv8 : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
  rcases Nat.mod_two_eq_zero_or_one α with hα | hα <;> rcases Nat.mod_two_eq_zero_or_one β with hβ | hβ <;>
    rcases hu4 with h1 | h1 <;> rcases hv4 with h2 | h2 <;> rcases hu8 with h3 | h3 | h3 | h3 <;>
    rcases hv8 with h4 | h4 | h4 | h4 <;> simp [hα, hβ, h1, h2, h3, h4]

/-! ## Multiplicativity and symmetry -/

theorem hOdd_mul_left (p : ℕ) [hp : Fact p.Prime] {a a' b : ℤ} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    hOdd (a * a') b p = hOdd a b p * hOdd a' b p := by
  unfold hOdd
  rw [splitP_mul p hp.out ha ha', legendreSym.mul]
  simp only [add_mul, pow_add, mul_pow]
  ring

theorem χ₄_mul (x y : ℤ) : χ₄ ((x * y : ℤ) : ZMod 4) = χ₄ (x : ZMod 4) * χ₄ (y : ZMod 4) := by
  push_cast; exact map_mul _ _ _

theorem χ₈_mul (x y : ℤ) : χ₈ ((x * y : ℤ) : ZMod 8) = χ₈ (x : ZMod 8) * χ₈ (y : ZMod 8) := by
  push_cast; exact map_mul _ _ _

theorem hTwo_mul_left {a a' b : ℤ} (ha : a ≠ 0) (ha' : a' ≠ 0) : hTwo (a * a') b = hTwo a b * hTwo a' b := by
  unfold hTwo
  rw [splitP_mul 2 Nat.prime_two ha ha', χ₄_mul, χ₈_mul]
  simp only [pow_add, mul_pow]
  ring

theorem hilbert_mul_left (p : ℕ) (hp : p.Prime) {a a' b : ℤ} (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0) :
    hilbert (a * a') b p = hilbert a b p * hilbert a' b p := by
  have : Fact p.Prime := ⟨hp⟩
  have haa' : a * a' ≠ 0 := mul_ne_zero ha ha'
  by_cases h2 : p = 2
  · subst h2
    rw [hilbert_two _ _ haa' hb, hilbert_two _ _ ha hb, hilbert_two _ _ ha' hb, hTwo_mul_left ha ha']
  · rw [hilbert_odd p h2 _ _ haa' hb, hilbert_odd p h2 _ _ ha hb, hilbert_odd p h2 _ _ ha' hb,
      hOdd_mul_left p ha ha']

theorem hilbert_comm (p : ℕ) (a b : ℤ) : hilbert a b p = hilbert b a p := by
  rcases hA : splitP p a with ⟨α, u⟩
  rcases hB : splitP p b with ⟨β, v⟩
  simp only [hilbert, hA, hB]
  generalize (α % 2 == 1) = x
  generalize (β % 2 == 1) = y
  generalize eps u = e1
  generalize eps v = e2
  generalize omega u = o1
  generalize omega v = o2
  by_cases h2 : (p == 2) = true
  · simp only [h2, ↓reduceIte]
    cases x <;> cases y <;> cases e1 <;> cases e2 <;> cases o1 <;> cases o2 <;> rfl
  · simp only [h2, Bool.false_eq_true, ↓reduceIte]
    cases x <;> cases y <;> simp [sgn, mul_comm]

/-! ## The real place and the product -/

/-- `(a, b)_∞ = −1` exactly when both are negative. -/
def hInf (a b : ℤ) : ℤ := if a < 0 ∧ b < 0 then -1 else 1

/-- `(a, b)_∞ ∏_{p ∈ S} (a, b)_p`. -/
def prodS (S : Finset ℕ) (a b : ℤ) : ℤ := hInf a b * ∏ p ∈ S, hilbert a b p

theorem hInf_mul_left {a a' b : ℤ} (ha : a ≠ 0) (ha' : a' ≠ 0) : hInf (a * a') b = hInf a b * hInf a' b := by
  unfold hInf
  by_cases hb : b < 0
  · rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne ha' with h2 | h2
    · have : ¬ a * a' < 0 := not_lt.mpr (le_of_lt (mul_pos_of_neg_of_neg h1 h2))
      simp [h1, h2, hb, this]
    · have : a * a' < 0 := mul_neg_of_neg_of_pos h1 h2
      simp [h1, not_lt.mpr h2.le, hb, this]
    · have : a * a' < 0 := mul_neg_of_pos_of_neg h1 h2
      simp [not_lt.mpr h1.le, h2, hb, this]
    · have : ¬ a * a' < 0 := not_lt.mpr (le_of_lt (mul_pos h1 h2))
      simp [not_lt.mpr h1.le, not_lt.mpr h2.le, hb, this]
  · simp [hb]

theorem hInf_comm (a b : ℤ) : hInf a b = hInf b a := by
  unfold hInf; simp only [and_comm]

theorem prodS_mul_left {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {a a' b : ℤ} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hb : b ≠ 0) : prodS S (a * a') b = prodS S a b * prodS S a' b := by
  unfold prodS
  rw [hInf_mul_left ha ha', Finset.prod_congr rfl fun p hp => hilbert_mul_left p (hS p hp) ha ha' hb,
    Finset.prod_mul_distrib]
  ring

theorem prodS_comm (S : Finset ℕ) (a b : ℤ) : prodS S a b = prodS S b a := by
  unfold prodS
  rw [hInf_comm, Finset.prod_congr rfl fun p _ => hilbert_comm p a b]

theorem splitP_unit (p : ℕ) (hp : p.Prime) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) : splitP p u = (0, u) := by
  have := splitP_of p hp (α := 0) hu
  simpa using this

theorem hilbert_trivial (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (hb : ¬ (p : ℤ) ∣ b) : hilbert a b p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (dvd_zero _)
  have hb0 : b ≠ 0 := by rintro rfl; exact hb (dvd_zero _)
  rw [hilbert_odd p hp2 a b ha0 hb0]
  unfold hOdd
  rw [splitP_unit p hp ha, splitP_unit p hp hb]
  simp

/-- The finite sets of primes the product formula is stated for. -/
def Good (S : Finset ℕ) (a b : ℤ) : Prop :=
  (∀ p ∈ S, p.Prime) ∧ 2 ∈ S ∧ (∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → p ∈ S) ∧
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ b → p ∈ S)

/-- Restricting the product to the primes that matter. -/
theorem prodS_restrict {S S₀ : Finset ℕ} {a b : ℤ} (hS : Good S a b) (h0 : S₀ ⊆ S)
    (hout : ∀ p ∈ S, p ∉ S₀ → p ≠ 2 ∧ ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b) : prodS S a b = prodS S₀ a b := by
  unfold prodS
  congr 1
  refine (Finset.prod_subset h0 fun p hp hn => ?_).symm
  obtain ⟨h2, ha, hb⟩ := hout p hp hn
  exact hilbert_trivial p (hS.1 p hp) h2 ha hb

/-! ## The generators -/

theorem splitP_prime_self (p : ℕ) (hp : p.Prime) : splitP p (p : ℤ) = (1, 1) := by
  have h := splitP_of p hp (α := 1) (u := 1) (by
    rw [Int.natCast_dvd_ofNat]; exact hp.not_dvd_one)
  simpa using h

theorem not_dvd_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) : ¬ (p : ℤ) ∣ (q : ℤ) := by
  rw [Int.natCast_dvd_natCast]
  intro h
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

theorem not_dvd_neg_one (p : ℕ) (hp : p.Prime) : ¬ (p : ℤ) ∣ (-1 : ℤ) := by
  rw [Int.dvd_neg, Int.natCast_dvd_ofNat]; exact hp.not_dvd_one

theorem epsN_pow (u : ℤ) (hu : ¬ (2 : ℤ) ∣ u) : (-1 : ℤ) ^ epsN u = χ₄ u := by
  rw [χ₄_odd hu]; unfold epsN; split_ifs <;> simp

theorem good_dvd {S : Finset ℕ} {a b : ℤ} (h : Good S a b) {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ a) : p ∈ S :=
  h.2.2.1 p hp hd

theorem odd_prime_mod4 (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) : (q : ℤ) % 4 = 1 ∨ (q : ℤ) % 4 = 3 := by
  have : q % 2 = 1 := (hq.eq_two_or_odd.resolve_left hq2)
  omega

theorem gen_neg_one_neg_one {S : Finset ℕ} (hS : Good S (-1) (-1)) : prodS S (-1) (-1) = 1 := by
  rw [prodS_restrict hS (S₀ := {2}) (by simpa using hS.2.1) fun p hp hn => ⟨by simpa using hn,
    not_dvd_neg_one p (hS.1 p hp), not_dvd_neg_one p (hS.1 p hp)⟩]
  decide

theorem gen_neg_one_prime {S : Finset ℕ} {r : ℕ} (hr : r.Prime) (hS : Good S (-1) r) : prodS S (-1) r = 1 := by
  have hr2 : r ∈ S := hS.2.2.2 r hr dvd_rfl
  by_cases h2 : r = 2
  · subst h2
    rw [prodS_restrict hS (S₀ := {2}) (by simpa using hS.2.1) fun p hp hn => ⟨by simpa using hn,
      not_dvd_neg_one p (hS.1 p hp), not_dvd_prime (hS.1 p hp) Nat.prime_two (by simpa using hn)⟩]
    decide
  · have : Fact r.Prime := ⟨hr⟩
    have hsub : ({2, r} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hS.2.1, hr2]
    rw [prodS_restrict hS hsub fun p hp hn => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact ⟨hn.1, not_dvd_neg_one p (hS.1 p hp), not_dvd_prime (hS.1 p hp) hr hn.2⟩]
    have hr2' : (2 : ℕ) ∉ ({r} : Finset ℕ) := by simpa using Ne.symm h2
    unfold prodS
    rw [Finset.prod_insert hr2', Finset.prod_singleton, hilbert_two _ _ (by norm_num) (by exact_mod_cast hr.ne_zero),
      hilbert_odd r h2 _ _ (by norm_num) (by exact_mod_cast hr.ne_zero)]
    have hro : ¬ (2 : ℤ) ∣ (r : ℤ) := not_dvd_prime Nat.prime_two hr (Ne.symm h2)
    unfold hTwo hOdd
    rw [splitP_unit 2 Nat.prime_two (not_dvd_neg_one 2 Nat.prime_two), splitP_unit 2 Nat.prime_two hro,
      splitP_unit r hr (not_dvd_neg_one r hr), splitP_prime_self r hr, legendreSym.at_neg_one h2]
    have hχ : χ₄ ((-1 : ℤ) : ZMod 4) = -1 := by decide
    have hinf : hInf (-1) (r : ℤ) = 1 := by unfold hInf; simp
    rw [hinf, hχ, epsN_pow _ hro]
    have hsq := χ₄_sq hro
    simp only [zero_mul, pow_zero, mul_one, pow_one, one_mul, Int.cast_natCast] at hsq ⊢
    linear_combination hsq

theorem neg_one_pow_half (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) : (-1 : ℤ) ^ (q / 2) = (-1) ^ epsN q := by
  rw [pow_of_sq_one (by norm_num : (-1 : ℤ) * -1 = 1), pow_of_sq_one (by norm_num : (-1 : ℤ) * -1 = 1)]
  unfold epsN
  rcases odd_prime_mod4 q hq hq2 with h | h
  · have : q / 2 % 2 = 0 := by omega
    simp [h, this]
  · have : q / 2 % 2 = 1 := by omega
    simp [h, this]

theorem splitP_two : splitP 2 (2 : ℤ) = (1, 1) := by decide

theorem not_dvd_two {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : ¬ (r : ℤ) ∣ (2 : ℤ) := by
  have := not_dvd_prime hr Nat.prime_two hr2
  simpa using this

theorem χ₄_one : χ₄ ((1 : ℤ) : ZMod 4) = 1 := by simp

theorem χ₈_one : χ₈ ((1 : ℤ) : ZMod 8) = 1 := by simp

/-- `(2, r)_2 (2, r)_r = 1` for an odd prime `r`: the second supplement. -/
theorem two_odd {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : hilbert 2 r 2 * hilbert 2 r r = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have hro : ¬ (2 : ℤ) ∣ (r : ℤ) := by simpa using not_dvd_prime Nat.prime_two hr (Ne.symm hr2)
  rw [hilbert_two _ _ (by norm_num) hr0, hilbert_odd r hr2 _ _ (by norm_num) hr0]
  unfold hTwo hOdd
  rw [splitP_two, splitP_unit 2 Nat.prime_two hro, splitP_unit r hr (not_dvd_two hr hr2), splitP_prime_self r hr,
    legendreSym.at_two hr2]
  have hsq := χ₈_sq hro
  simp only [χ₄_one, χ₈_one, one_pow, pow_one, pow_zero, zero_mul, mul_one, one_mul, legendreSym.at_one,
    Int.cast_natCast] at hsq ⊢
  linear_combination hsq

/-- `(q, q)_2 (q, q)_q = 1` for an odd prime `q`. -/
theorem odd_self {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : hilbert q q 2 * hilbert q q q = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hqo : ¬ (2 : ℤ) ∣ (q : ℤ) := by simpa using not_dvd_prime Nat.prime_two hq (Ne.symm hq2)
  rw [hilbert_two _ _ hq0 hq0, hilbert_odd q hq2 _ _ hq0 hq0]
  unfold hTwo hOdd
  rw [splitP_unit 2 Nat.prime_two hqo, splitP_prime_self q hq]
  simp only [pow_zero, mul_one, one_mul, legendreSym.at_one, one_pow]
  rw [← epsN_pow _ hqo, neg_one_pow_half q hq hq2, ← pow_mul, ← pow_add]
  unfold epsN
  split_ifs <;> norm_num

/-- `(q, r)_2 (q, r)_q (q, r)_r = 1` for distinct odd primes: quadratic reciprocity. -/
theorem odd_odd {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r) :
    hilbert q r 2 * hilbert q r q * hilbert q r r = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have hqo : ¬ (2 : ℤ) ∣ (q : ℤ) := by simpa using not_dvd_prime Nat.prime_two hq (Ne.symm hq2)
  have hro : ¬ (2 : ℤ) ∣ (r : ℤ) := by simpa using not_dvd_prime Nat.prime_two hr (Ne.symm hr2)
  rw [hilbert_two _ _ hq0 hr0, hilbert_odd q hq2 _ _ hq0 hr0, hilbert_odd r hr2 _ _ hq0 hr0]
  unfold hTwo hOdd
  rw [splitP_unit 2 Nat.prime_two hqo, splitP_unit 2 Nat.prime_two hro, splitP_prime_self q hq,
    splitP_unit q hq (not_dvd_prime hq hr hqr), splitP_unit r hr (not_dvd_prime hr hq (Ne.symm hqr)),
    splitP_prime_self r hr]
  have qr := legendreSym.quadratic_reciprocity hr2 hq2 (Ne.symm hqr)
  simp only [pow_zero, mul_one, one_mul, mul_zero, zero_mul, pow_one, legendreSym.at_one]
  have e : legendreSym q (r : ℤ) * legendreSym r (q : ℤ) = (-1) ^ (r / 2 * (q / 2)) := qr
  rw [show χ₄ ((q : ℤ) : ZMod 4) ^ epsN (r : ℤ) * legendreSym q (r : ℤ) * legendreSym r (q : ℤ) =
    χ₄ ((q : ℤ) : ZMod 4) ^ epsN (r : ℤ) * (legendreSym q (r : ℤ) * legendreSym r (q : ℤ)) by ring, e,
    χ₄_odd hqo, pow_of_sq_one (by norm_num : (-1 : ℤ) * -1 = 1)]
  unfold epsN
  rcases odd_prime_mod4 q hq hq2 with h1 | h1 <;> rcases odd_prime_mod4 r hr hr2 with h2 | h2
  · have : r / 2 * (q / 2) % 2 = 0 := by
      have a1 : q / 2 % 2 = 0 := by omega
      simp [Nat.mul_mod, a1]
    simp [h1, h2, this]
  · have : r / 2 * (q / 2) % 2 = 0 := by
      have a1 : q / 2 % 2 = 0 := by omega
      simp [Nat.mul_mod, a1]
    simp [h1, h2, this]
  · have : r / 2 * (q / 2) % 2 = 0 := by
      have a1 : r / 2 % 2 = 0 := by omega
      simp [Nat.mul_mod, a1]
    simp [h1, h2, this]
  · have : r / 2 * (q / 2) % 2 = 1 := by
      have a1 : r / 2 % 2 = 1 := by omega
      have a2 : q / 2 % 2 = 1 := by omega
      simp [Nat.mul_mod, a1, a2]
    simp [h1, h2, this]

theorem gen_prime_prime {S : Finset ℕ} {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hS : Good S q r) :
    prodS S q r = 1 := by
  have hqS : q ∈ S := hS.2.2.1 q hq dvd_rfl
  have hrS : r ∈ S := hS.2.2.2 r hr dvd_rfl
  have hinf : hInf (q : ℤ) (r : ℤ) = 1 := by unfold hInf; simp
  have out : ∀ S₀ : Finset ℕ, (∀ p, p ∉ S₀ → p ≠ 2 ∧ p ≠ q ∧ p ≠ r) → ∀ p ∈ S, p ∉ S₀ →
      p ≠ 2 ∧ ¬ (p : ℤ) ∣ (q : ℤ) ∧ ¬ (p : ℤ) ∣ (r : ℤ) := fun S₀ h p hp hn =>
    ⟨(h p hn).1, not_dvd_prime (hS.1 p hp) hq (h p hn).2.1, not_dvd_prime (hS.1 p hp) hr (h p hn).2.2⟩
  by_cases hq2 : q = 2 <;> by_cases hr2 : r = 2
  · subst hq2; subst hr2
    rw [prodS_restrict hS (S₀ := {2}) (by simpa using hS.2.1) (out _ fun p hp => by simp at hp; omega)]
    decide
  · subst hq2
    rw [prodS_restrict hS (S₀ := {2, r}) (by intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hS.2.1, hrS])
      (out _ fun p hp => by simp at hp; omega)]
    unfold prodS
    rw [hinf, one_mul, Finset.prod_insert (by simpa using Ne.symm hr2), Finset.prod_singleton]
    exact two_odd hr hr2
  · subst hr2
    rw [prodS_restrict hS (S₀ := {2, q}) (by intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hS.2.1, hqS])
      (out _ fun p hp => by simp at hp; omega)]
    unfold prodS
    rw [hinf, one_mul, Finset.prod_insert (by simpa using Ne.symm hq2), Finset.prod_singleton, hilbert_comm 2,
      hilbert_comm q]
    exact two_odd hq hq2
  · by_cases hqr : q = r
    · subst hqr
      rw [prodS_restrict hS (S₀ := {2, q}) (by intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hS.2.1, hqS])
        (out _ fun p hp => by simp at hp; omega)]
      unfold prodS
      rw [hinf, one_mul, Finset.prod_insert (by simpa using Ne.symm hq2), Finset.prod_singleton]
      exact odd_self hq hq2
    · rw [prodS_restrict hS (S₀ := {2, q, r})
        (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl; exacts [hS.2.1, hqS, hrS])
        (out _ fun p hp => by simp at hp; omega)]
      unfold prodS
      rw [hinf, one_mul, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simpa using hqr),
        Finset.prod_singleton, ← mul_assoc]
      exact odd_odd hq hr hq2 hr2 hqr

/-! ## The product formula -/

theorem not_dvd_one (p : ℕ) (hp : p.Prime) : ¬ (p : ℤ) ∣ (1 : ℤ) := by
  rw [Int.natCast_dvd_ofNat]; exact hp.not_dvd_one

theorem prodS_one {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {b : ℤ} (hb : b ≠ 0) : prodS S 1 b = 1 := by
  unfold prodS
  rw [Finset.prod_eq_one fun p hp => ?_]
  · simp [hInf]
  have : Fact p.Prime := ⟨hS p hp⟩
  by_cases h2 : p = 2
  · subst h2
    rw [hilbert_two 1 b one_ne_zero hb]
    unfold hTwo
    rw [splitP_unit 2 Nat.prime_two (not_dvd_one 2 Nat.prime_two)]
    simp
  · rw [hilbert_odd p h2 1 b one_ne_zero hb]
    unfold hOdd
    rw [splitP_unit p (hS p hp) (not_dvd_one p (hS p hp))]
    simp

/-- Generation in the first argument: the product formula for `−1` and every prime gives it for every `a ≠ 0`. -/
theorem left_gen {b : ℤ} (hb : b ≠ 0) (hneg : ∀ S, Good S (-1) b → prodS S (-1) b = 1)
    (hpr : ∀ q : ℕ, q.Prime → ∀ S, Good S q b → prodS S q b = 1) :
    ∀ a : ℤ, a ≠ 0 → ∀ S, Good S a b → prodS S a b = 1 := by
  have nat_case : ∀ n : ℕ, n ≠ 0 → ∀ S, Good S n b → prodS S n b = 1 := by
    intro n
    induction n using induction_on_primes with
    | zero => intro h; exact absurd rfl h
    | one => intro _ S hS; exact prodS_one hS.1 hb
    | prime_mul p m hp ih =>
      intro hpm S hS
      have hm : m ≠ 0 := by rintro rfl; simp at hpm
      have gp : Good S p b := ⟨hS.1, hS.2.1, fun r hr hd => hS.2.2.1 r hr (by push_cast; exact Dvd.dvd.mul_right hd _),
        hS.2.2.2⟩
      have gm : Good S m b := ⟨hS.1, hS.2.1, fun r hr hd => hS.2.2.1 r hr (by push_cast; exact Dvd.dvd.mul_left hd _),
        hS.2.2.2⟩
      push_cast
      rw [prodS_mul_left hS.1 (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hm) hb, hpr p hp S gp, ih hm S gm,
        one_mul]
  intro a ha S hS
  have hn : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  rcases Int.natAbs_eq a with h | h
  · rw [h] at hS ⊢; exact nat_case _ hn S hS
  · have gn : Good S (a.natAbs : ℤ) b := ⟨hS.1, hS.2.1, fun r hr hd => hS.2.2.1 r hr (by rw [h]; exact (Int.dvd_neg).mpr hd),
      hS.2.2.2⟩
    have g1 : Good S (-1) b := ⟨hS.1, hS.2.1, fun r hr hd => absurd hd (not_dvd_neg_one r hr), hS.2.2.2⟩
    rw [h, show -(a.natAbs : ℤ) = (-1) * (a.natAbs : ℤ) by ring,
      prodS_mul_left hS.1 (by norm_num) (by exact_mod_cast hn) hb, hneg S g1, nat_case _ hn S gn, one_mul]

theorem good_comm {S : Finset ℕ} {a b : ℤ} (h : Good S a b) : Good S b a := ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩

/-- **Hilbert's product formula over ℚ.** For nonzero integers `a`, `b` and a finite set `S` of primes containing 2
and every prime dividing `a` or `b`, `(a, b)_∞ ∏_{p ∈ S} (a, b)_p = 1`. -/
@[gaimua_req "GM-TGD-004"]
theorem product_formula {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) {S : Finset ℕ} (hS : Good S a b) : prodS S a b = 1 := by
  -- the generators −1 and the primes, in the second argument, against any first argument that is a generator
  have neg_b : ∀ b : ℤ, b ≠ 0 → ∀ S, Good S (-1) b → prodS S (-1) b = 1 := by
    intro b hb S hS
    rw [prodS_comm]
    refine left_gen (by norm_num) (fun S hS => gen_neg_one_neg_one hS) (fun r hr S hS => ?_) b hb S (good_comm hS)
    rw [prodS_comm]; exact gen_neg_one_prime hr (good_comm hS)
  have prime_b : ∀ q : ℕ, q.Prime → ∀ b : ℤ, b ≠ 0 → ∀ S, Good S q b → prodS S q b = 1 := by
    intro q hq b hb S hS
    rw [prodS_comm]
    refine left_gen (by exact_mod_cast hq.ne_zero) (fun S hS => ?_) (fun r hr S hS => ?_) b hb S (good_comm hS)
    · exact gen_neg_one_prime hq hS
    · exact gen_prime_prime hr hq hS
  exact left_gen hb (fun S hS => neg_b b hb S hS) (fun q hq S hS => prime_b q hq b hb S hS) a ha S hS

/-! ## The determination theorem of rank 2 (R-5) -/

/-- `(x, −1)_p` depends only on the square class of `x` at `p`. -/
theorem hilbert_neg_one_of_sqClass (p : ℕ) (hp : p.Prime) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : sqClass x p = sqClass y p) : hilbert x (-1) p = hilbert y (-1) p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, nx⟩ := splitP_spec p hp.two_le x hx
  obtain ⟨_, ny⟩ := splitP_spec p hp.two_le y hy
  unfold sqClass at h
  rcases hX : splitP p x with ⟨α, u⟩
  rcases hY : splitP p y with ⟨β, v⟩
  rw [hX] at h nx
  rw [hY] at h ny
  simp only [Prod.mk.injEq] at h nx ny
  by_cases h2 : p = 2
  · subst h2
    rw [hilbert_two _ _ hx (by norm_num), hilbert_two _ _ hy (by norm_num)]
    unfold hTwo
    rw [hX, hY, splitP_unit 2 Nat.prime_two (not_dvd_neg_one 2 Nat.prime_two)]
    simp only [beq_self_eq_true, ↓reduceIte] at h
    have hm : u % 4 = v % 4 := by omega
    have e1 : epsN (-1) = 1 := by decide
    have c8 : χ₈ ((-1 : ℤ) : ZMod 8) = 1 := by decide
    rw [e1, c8, χ₄_odd nx, χ₄_odd ny, hm]
    simp
  · rw [hilbert_odd p h2 _ _ hx (by norm_num), hilbert_odd p h2 _ _ hy (by norm_num)]
    unfold hOdd
    rw [hX, hY, splitP_unit p hp (not_dvd_neg_one p hp)]
    have hn1 := legendreSym_sq p (not_dvd_neg_one p hp)
    simp only [mul_zero, zero_mul, pow_zero, one_mul, mul_one]
    rw [pow_of_sq_one hn1, pow_of_sq_one hn1, h.1]

theorem hasse_two (a b : ℤ) (p : ℕ) : hasse [a, b] p = hilbert a b p := by
  simp [hasse]

theorem disc_two (a b : ℤ) : disc [a, b] = a * b := by
  simp [disc]

/-- The signature of `⟨a, b⟩` from the two signs. -/
theorem signs_two {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    signs [a, b] = if a < 0 ∧ b < 0 then (0, 2) else if a * b < 0 then (1, 1) else (2, 0) := by
  unfold signs
  rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2
  · have : ¬ a * b < 0 := not_lt.mpr (mul_pos_of_neg_of_neg h1 h2).le
    simp [h1, h2, not_lt.mpr h1.le, not_lt.mpr h2.le]
  · have : a * b < 0 := mul_neg_of_neg_of_pos h1 h2
    simp [h1, h2, not_lt.mpr h1.le, not_lt.mpr h2.le, this]
  · have : a * b < 0 := mul_neg_of_pos_of_neg h1 h2
    simp [h1, h2, not_lt.mpr h1.le, not_lt.mpr h2.le, this]
  · have : ¬ a * b < 0 := not_lt.mpr (mul_pos h1 h2).le
    simp [h1, h2, not_lt.mpr h1.le, not_lt.mpr h2.le, this]

/-- **The local data at the finite places determine the signature of a rank-2 diagonal form** (R-5). If the
discriminant square classes and the Hasse invariants of `⟨a, b⟩` and `⟨a', b'⟩` agree at every prime of a set `S`
containing 2 and every prime dividing an entry, the signatures agree: the product formula is the gluing condition
that carries the finite data to the real place. -/
@[gaimua_req "GM-TGD-004"]
theorem rank2_determined {a b a' b' : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (h2 : 2 ∈ S) (hcov : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a * b * (a' * b') → p ∈ S)
    (hloc : ∀ p ∈ S, localAt [a, b] p = localAt [a', b'] p) : signs [a, b] = signs [a', b'] := by
  have hd : a * b ≠ 0 := mul_ne_zero ha hb
  have hd' : a' * b' ≠ 0 := mul_ne_zero ha' hb'
  have cov : ∀ x : ℤ, (∀ p : ℕ, p.Prime → (p : ℤ) ∣ x → (p : ℤ) ∣ a * b * (a' * b')) →
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ x → p ∈ S := fun x hx p hp hd => hcov p hp (hx p hp hd)
  have g1 : Good S a b := ⟨hS, h2, cov a fun p _ h => by exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _,
    cov b fun p _ h => by exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h _) _⟩
  have g2 : Good S a' b' := ⟨hS, h2, cov a' fun p _ h => by exact Dvd.dvd.mul_left (Dvd.dvd.mul_right h _) _,
    cov b' fun p _ h => by exact Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _⟩
  have g3 : Good S (a * b) (-1) := ⟨hS, h2, cov _ fun p _ h => Dvd.dvd.mul_right h _,
    fun p hp h => absurd h (not_dvd_neg_one p hp)⟩
  have g4 : Good S (a' * b') (-1) := ⟨hS, h2, cov _ fun p _ h => Dvd.dvd.mul_left h _,
    fun p hp h => absurd h (not_dvd_neg_one p hp)⟩
  -- the local data, read from the checker's record
  have hH : ∀ p ∈ S, hilbert a b p = hilbert a' b' p := fun p hp => by
    have := hloc p hp; simp only [localAt, Prod.mk.injEq, hasse_two] at this; exact this.2.2
  have hQ : ∀ p ∈ S, sqClass (a * b) p = sqClass (a' * b') p := fun p hp => by
    have := hloc p hp; simp only [localAt, Prod.mk.injEq, disc_two] at this; exact this.2.1
  -- the real place, by the product formula
  have pf1 := product_formula ha hb g1
  have pf2 := product_formula ha' hb' g2
  have pf3 := product_formula hd (by norm_num) g3
  have pf4 := product_formula hd' (by norm_num) g4
  unfold prodS at pf1 pf2 pf3 pf4
  rw [Finset.prod_congr rfl hH] at pf1
  rw [Finset.prod_congr rfl fun p hp => hilbert_neg_one_of_sqClass p (hS p hp) hd hd' (hQ p hp)] at pf3
  have unit : ∀ x : ℤ, x = 1 ∨ x = -1 → ∀ y z : ℤ, x * y = 1 → z * y = 1 → x = z := by
    intro x _ y z h1 h2
    have : y ≠ 0 := by rintro rfl; simp at h1
    exact mul_right_cancel₀ this (h1.trans h2.symm)
  have hinf_ab : hInf a b = hInf a' b' := unit _ (by unfold hInf; split_ifs <;> simp) _ _ pf1 pf2
  have hinf_d : hInf (a * b) (-1) = hInf (a' * b') (-1) := unit _ (by unfold hInf; split_ifs <;> simp) _ _ pf3 pf4
  -- the signature from the two signs
  unfold hInf at hinf_ab hinf_d
  have e : (-1 : ℤ) < 0 := by norm_num
  have hd_iff : a * b < 0 ↔ a' * b' < 0 := by
    simp only [e, and_true] at hinf_d
    by_cases h : a * b < 0 <;> by_cases h' : a' * b' < 0 <;> simp [h, h'] at hinf_d ⊢
  have hab_iff : (a < 0 ∧ b < 0) ↔ (a' < 0 ∧ b' < 0) := by
    by_cases h : a < 0 ∧ b < 0 <;> by_cases h' : a' < 0 ∧ b' < 0 <;> simp only [h, h', ↓reduceIte] at hinf_ab ⊢ <;>
      trivial
  rw [signs_two ha hb, signs_two ha' hb']
  simp only [hab_iff, hd_iff]

/-- The checker's trial division is sound. -/
theorem isPrime_sound {p : ℕ} (h : isPrime p = true) : p.Prime := by
  simp only [isPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hm := Nat.minFac_sq_le_self (by omega) hnp
  have hm2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hle : p.minFac < p + 1 := by nlinarith
  rcases hall p.minFac hle with (h | h) | h
  · omega
  · nlinarith
  · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

/-- **No local-invariant certificate exists in rank 2** once the listed primes contain 2 and every prime dividing an
entry: the checker refuses every such pair. The certificates of R-1 and C-2 exist only from rank 4 on. -/
@[gaimua_req "GM-TGD-004"]
theorem no_rank2_certificate (a b a' b' : ℤ) (primes : List ℕ) (h2 : 2 ∈ primes)
    (hcov : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a * b * (a' * b') → p ∈ primes) :
    checkLocalInvariant [a, b] [a', b'] primes = false := by
  by_contra hc
  have hc' : checkLocalInvariant [a, b] [a', b'] primes = true := by simpa using hc
  have hent : [a, b].all (· != 0) = true ∧ [a', b'].all (· != 0) = true ∧ primes.all isPrime = true := by
    simp only [checkLocalInvariant, Bool.and_eq_true] at hc'
    exact ⟨hc'.1.1.1.1.1.1, hc'.1.1.1.1.1.2, hc'.1.1.2⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
    List.all_eq_true] at hent
  obtain ⟨⟨ha, hb⟩, ⟨ha', hb'⟩, hpr⟩ := hent
  obtain ⟨_, hloc, hsig⟩ := localInvariant_sound _ _ _ hc'
  exact hsig (rank2_determined ha hb ha' hb' (S := primes.toFinset) (fun p hp => isPrime_sound
    (hpr p (List.mem_toFinset.mp hp))) (List.mem_toFinset.mpr h2) (fun p hp hd => List.mem_toFinset.mpr
    (hcov p hp hd)) fun p hp => hloc p (List.mem_toFinset.mp hp))

/-- Controls: the product formula on a sample (the real symbol and the symbols at 2, 3, 7 of `(−21, −1)`), and a
rank-2 pair the checker refuses at `{2, 3}`. -/
theorem controls :
    hInf (-21) (-1) * (hilbert (-21) (-1) 2 * hilbert (-21) (-1) 3 * hilbert (-21) (-1) 7) = 1 ∧
    checkLocalInvariant [1, 3] [-1, -3] [2, 3] = false := by
  decide

end GaiMua.Base.Hilbert
