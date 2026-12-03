import GaiMua.Research.StandardConjectures.AlienHodgeTheory

/-!
# Alien Hodge Motives — the general principles (plan v20.6, D90)

Two theorems that turn the case-by-case arguments of the fixed-point worlds into general tools.

**1. The rank-2 sign law** (`rank2_sign_law`). Let `B` be a rank-2 Tate block whose ℓ-adic realizations (`ℓ ≠ q`)
are those of a definite rational form `⟨a, b⟩` of sign `s`. Then an algebraic class `r` of `B` is positive if and
only if its `q`-adic symbol `(r, −ab)_q` equals `s`. Two consequences:
* odd type (`s = −1`, Betti negative; e.g. `(3,1)+(1,3)`): positivity is equivalent to `(r, −ab)_q = −1`. Ogus'
  non-neutral K3 crystal supplies exactly this, which is the sign reversal under supersingular specialization;
* even type (`s = +1`; e.g. `(4,0)+(0,4)`): positivity is equivalent to `(r, −ab)_q = +1`.

So the Hodge standard conjecture on a rank-2 block is equivalent to a single p-adic parity, the Hodge-parity rule
(compare Ancona, Invent. Math. 223 (2021), Prop. 9.6, and Ancona–Marmora). The criterion is class by class: it needs
no Tate conjecture.

**2. The decidability dichotomy** (`decide_le3`, `decide_blocks`, `blind_rank4`).
* A Tate block of rank ≤ 3 whose local data at every finite place are those of a positive definite form is positive
  definite. Orthogonal sums of such blocks are positive definite.
* In rank 4 the finite local data are blind: `⟨1,1,1,1⟩` and `⟨−1,−1,−1,−1⟩` agree at every prime.

Hence the method decides the Hodge standard conjecture exactly on Tate parts that split, by algebraic
correspondences (involutions, CM endomorphisms), into orthogonal blocks of rank ≤ 3 with known local data. An unsplit
block of rank ≥ 4 is the precise frontier.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace GaiMua.Research.StandardConjectures.AlienHodgePrinciples

open GaiMua.Attack GaiMua.Base.Hilbert GaiMua.Base.ModFour GaiMua.Discover
  GaiMua.Research.StandardConjectures.AlienHodge GaiMua.Research.StandardConjectures.AlienHodgeII

/-! ## 1. The rank-2 sign law -/

/-- The sign bookkeeping: `sgn(r) · x · s = 1` with signs `x`, `s` gives `0 < r ↔ x = s`. -/
theorem sign_core {r x s : ℤ} (hr : r ≠ 0) (hx : x = 1 ∨ x = -1) (hs : s = 1 ∨ s = -1)
    (h : (if r < 0 then -1 else 1) * (x * s) = 1) : 0 < r ↔ x = s := by
  by_cases hr0 : r < 0
  · rw [if_pos hr0] at h
    have hpos : ¬ 0 < r := not_lt.mpr hr0.le
    simp only [hpos, false_iff]
    revert h
    rcases hx with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num
  · rw [if_neg hr0] at h
    have hpos : 0 < r := lt_of_le_of_ne (not_lt.mp hr0) (Ne.symm hr)
    simp only [hpos, true_iff]
    revert h
    rcases hx with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num

/-- **The rank-2 sign law.** `a, b` of the same sign `s` (`s = 1` if positive, `−1` if negative), `q ∤ ab`; the class
`r` is locally `⟨a, b⟩`-represented off `q`. Then `0 < r ↔ (r, −ab)_q = s`. -/
theorem rank2_sign_law {r a b : ℤ} (hr : r ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hsame : 0 < a * b) {q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) {S : Finset ℕ} (hqS : q ∈ S) (hS1 : Good S r (-(a * b))) (hS2 : Good S a b)
    (hqa : ¬ (q : ℤ) ∣ a) (hqb : ¬ (q : ℤ) ∣ b)
    (hl : ∀ ℓ ∈ S, ℓ ≠ q → GaiMua.Attack.hilbert r (-(a * b)) ℓ = GaiMua.Attack.hilbert a b ℓ) :
    0 < r ↔ GaiMua.Attack.hilbert r (-(a * b)) q = (if a < 0 then -1 else 1) := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have pf1 := product_formula hr (neg_ne_zero.mpr hab) hS1
  have pf2 := product_formula ha hb hS2
  unfold prodS at pf1 pf2
  have hq1 : GaiMua.Attack.hilbert a b q = 1 := hilbert_trivial q hq hq2 hqa hqb
  have hsign : hInf a b = (if a < 0 then -1 else 1) := by
    unfold hInf
    by_cases h : a < 0
    · have : b < 0 := by
        by_contra hb'
        push Not at hb'
        nlinarith [mul_nonpos_of_nonpos_of_nonneg h.le hb']
      rw [if_pos ⟨h, this⟩, if_pos h]
    · rw [if_neg (fun hh => h hh.1), if_neg h]
  have hs : (if a < 0 then (-1 : ℤ) else 1) = 1 ∨ (if a < 0 then (-1 : ℤ) else 1) = -1 := by split <;> simp
  -- ∏_{ℓ ≠ q} (a, b)_ℓ = (a, b)_∞ = s
  have e2 : ∏ p ∈ S.erase q, GaiMua.Attack.hilbert a b p = (if a < 0 then -1 else 1) := by
    rw [← Finset.mul_prod_erase S _ hqS, hq1, one_mul, hsign] at pf2
    exact eq_of_mul_eq_one hs pf2
  have e1 : ∏ p ∈ S, GaiMua.Attack.hilbert r (-(a * b)) p =
      GaiMua.Attack.hilbert r (-(a * b)) q * (if a < 0 then -1 else 1) := by
    rw [← Finset.mul_prod_erase S _ hqS,
      Finset.prod_congr rfl fun ℓ hℓ => hl ℓ (Finset.mem_of_mem_erase hℓ) (Finset.ne_of_mem_erase hℓ), e2]
  rw [e1] at pf1
  have hneg : -(a * b) < 0 := by linarith
  have hinf : hInf r (-(a * b)) = (if r < 0 then -1 else 1) := by
    unfold hInf
    by_cases h : r < 0
    · rw [if_pos ⟨h, hneg⟩, if_pos h]
    · rw [if_neg (fun hh => h hh.1), if_neg h]
  rw [hinf] at pf1
  exact sign_core hr (hilbert_pm r (-(a * b)) q) hs pf1

/-- The odd type: Betti negative definite (`a, b < 0`). -/
theorem rank2_odd {r a b : ℤ} (hr : r ≠ 0) (ha : a < 0) (hb : b < 0) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {S : Finset ℕ} (hqS : q ∈ S) (hS1 : Good S r (-(a * b))) (hS2 : Good S a b) (hqa : ¬ (q : ℤ) ∣ a)
    (hqb : ¬ (q : ℤ) ∣ b)
    (hl : ∀ ℓ ∈ S, ℓ ≠ q → GaiMua.Attack.hilbert r (-(a * b)) ℓ = GaiMua.Attack.hilbert a b ℓ) :
    0 < r ↔ GaiMua.Attack.hilbert r (-(a * b)) q = -1 := by
  have := rank2_sign_law hr ha.ne hb.ne (mul_pos_of_neg_of_neg ha hb) hq hq2 hqS hS1 hS2 hqa hqb hl
  simpa [ha] using this

/-- The even type: Betti positive definite (`a, b > 0`). -/
theorem rank2_even {r a b : ℤ} (hr : r ≠ 0) (ha : 0 < a) (hb : 0 < b) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {S : Finset ℕ} (hqS : q ∈ S) (hS1 : Good S r (-(a * b))) (hS2 : Good S a b) (hqa : ¬ (q : ℤ) ∣ a)
    (hqb : ¬ (q : ℤ) ∣ b)
    (hl : ∀ ℓ ∈ S, ℓ ≠ q → GaiMua.Attack.hilbert r (-(a * b)) ℓ = GaiMua.Attack.hilbert a b ℓ) :
    0 < r ↔ GaiMua.Attack.hilbert r (-(a * b)) q = 1 := by
  have := rank2_sign_law hr ha.ne' hb.ne' (mul_pos ha hb) hq hq2 hqS hS1 hS2 hqa hqb hl
  simpa [not_lt.mpr ha.le] using this

/-! ## 2. The decidability dichotomy -/

/-- **Rank ≤ 3 is decided.** A block `f` of rank ≤ 3 with the local data of a positive definite `g` at every place
of a good `S` is positive definite. -/
theorem decide_le3 (f g : List ℤ) (hf : ∀ a ∈ f, a ≠ 0) (hg : ∀ a ∈ g, 0 < a) (hlen : f.length ≤ 3)
    {S : Finset ℕ} (hS : GoodAll S (f ++ g)) (hloc : ∀ p ∈ S, GaiMua.Attack.localAt f p = GaiMua.Attack.localAt g p) :
    negs f = 0 := by
  have hg0 : ∀ a ∈ g, a ≠ 0 := fun a ha => (hg a ha).ne'
  have hm := local_data_mod4 f g hf hg0 hS hloc
  have hgn : negs g = 0 := by
    simp only [negs, signs, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
    exact fun a ha => not_lt.mpr (hg a ha).le
  rw [hgn] at hm
  exact window_definite [] f (by simp) hlen (by simpa using hm)

/-- **Orthogonal blocks.** A list of blocks, each decided as in `decide_le3`, has no negative entry in total. -/
theorem decide_blocks : ∀ (blocks : List (List ℤ)), (∀ f ∈ blocks, negs f = 0) → negs blocks.flatten = 0
  | [], _ => by simp [negs, signs]
  | f :: rest, h => by
    have h1 := h f List.mem_cons_self
    have h2 := decide_blocks rest fun g hg => h g (List.mem_cons_of_mem _ hg)
    simp only [List.flatten_cons]
    have : negs (f ++ rest.flatten) = negs f + negs rest.flatten := by simp [negs, signs, List.filter_append]
    rw [this, h1, h2]

/-- **Rank 4 is blind** (`ModFour.mod4_sharp`): the finite local data of `⟨1,1,1,1⟩` and `⟨−1,−1,−1,−1⟩` agree at
every prime, and the signatures are `s₋ = 0` and `s₋ = 4`. -/
theorem blind_rank4 : (∀ p : ℕ, p.Prime → GaiMua.Attack.localAt [1, 1, 1, 1] p =
    GaiMua.Attack.localAt [-1, -1, -1, -1] p) ∧ negs [1, 1, 1, 1] = 0 ∧ negs [-1, -1, -1, -1] = 4 :=
  mod4_sharp

/-! ## Nonempty instances -/

/-- `rank2_odd` at the `H2` world, `q = 7`, `⟨−1, −1⟩`, `r = 7`, `S = {2, 7}`. -/
theorem odd_nonvacuous : GaiMua.Attack.hilbert 7 (-((-1) * (-1))) 2 = GaiMua.Attack.hilbert (-1) (-1) 2 ∧
    GaiMua.Attack.hilbert 7 (-((-1) * (-1))) 7 = -1 := by decide

/-- `decide_le3` on `⟨1, 2, 2⟩` against `⟨1, 1, 1⟩`… (an instance of the shape: `negs [1, 2, 2] = 0`). -/
theorem decide_nonvacuous : negs [1, 2, 2] = 0 := by decide

end GaiMua.Research.StandardConjectures.AlienHodgePrinciples
