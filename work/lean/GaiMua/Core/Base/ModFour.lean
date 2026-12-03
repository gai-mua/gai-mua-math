module

public import GaiMua.Core.Base.Hilbert
public import GaiMua.Core.Discover.Separate

/-!
# The local data determine the negative index exactly modulo 4 (M4.5-8, route M; `work/m5/ROUTE-M.md` §2.1)

A quadratic form over `ℚ` is determined by its rank, discriminant, Hasse invariants at every place and real signature
(Hasse–Minkowski). The finite places reach the real place only through the product formula. For diagonal forms with
nonzero integer entries, in any rank:

* `local_data_mod4` — if the local data (rank, discriminant square class, Hasse invariant) of `f` and `g` agree at
  every prime of a set `S` containing 2 and every prime dividing an entry, then `s₋(f) ≡ s₋(g) (mod 4)`. The
  discriminant fixes `s₋` mod 2 and the real Hasse invariant `(−1)^{C(s₋, 2)}` — carried to the real place by the
  product formula — fixes it mod 4;
* `mod4_sharp` — and no more: `⟨1, 1, 1, 1⟩` and `⟨−1, −1, −1, −1⟩` have the same local data at every prime, and
  `s₋ = 0` against `s₋ = 4`;
* `window_definite` — the window: if `s₋ ≡ 0 (mod 4)` on `w ++ u` with `w` positive and `u` of rank at most 3, then `u`
  is positive.

For the arithmetic summit (Hodge type in characteristic `p`) this is the certified no-go of route M: data at the finite
places alone — the ℓ-adic and p-adic realizations, and, by the Conway–Sloane oddity formula, integral lattice data as
well — cannot decide the real signature beyond `s₋ mod 4`; the result of Ancona–Marmora (signature modulo 4 for
varieties with a CM lifting) sits exactly at this boundary. A rank-3 or smaller unknown block is decided by the window.
-/

@[expose] public section

namespace GaiMua.Base.ModFour

open GaiMua.Attack GaiMua.Base.Hilbert GaiMua.Discover

/-! ## The Hasse invariant as a product, at every place -/

/-- `∏_j (a, bⱼ)_p`. -/
def row (a : ℤ) (rest : List ℤ) (p : ℕ) : ℤ := (rest.map (hilbert a · p)).prod

/-- `∏_j (a, bⱼ)_∞`. -/
def rowInf (a : ℤ) (rest : List ℤ) : ℤ := (rest.map (hInf a ·)).prod

/-- The real Hasse invariant `∏_{i<j} (aᵢ, aⱼ)_∞`. -/
def hasseInf : List ℤ → ℤ
  | [] => 1
  | a :: rest => rowInf a rest * hasseInf rest

theorem hasse_cons (a : ℤ) (rest : List ℤ) (p : ℕ) : hasse (a :: rest) p = row a rest p * hasse rest p := by
  simp only [hasse, row, List.prod_eq_foldl]

/-- The primes that matter for a form. -/
def GoodAll (S : Finset ℕ) (f : List ℤ) : Prop :=
  (∀ p ∈ S, p.Prime) ∧ 2 ∈ S ∧ ∀ a ∈ f, ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → p ∈ S

theorem goodAll_pair {S : Finset ℕ} {f : List ℤ} (h : GoodAll S f) {a b : ℤ} (ha : a ∈ f) (hb : b ∈ f) :
    Good S a b := ⟨h.1, h.2.1, h.2.2 a ha, h.2.2 b hb⟩

theorem row_formula {S : Finset ℕ} {f : List ℤ} (hS : GoodAll S f) {a : ℤ} (ha0 : a ≠ 0) (ha : a ∈ f) :
    ∀ rest : List ℤ, (∀ b ∈ rest, b ∈ f ∧ b ≠ 0) → rowInf a rest * ∏ p ∈ S, row a rest p = 1
  | [], _ => by simp [rowInf, row]
  | b :: rest, h => by
    have ih := row_formula hS ha0 ha rest fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨hbf, hb0⟩ := h b List.mem_cons_self
    have pf := product_formula ha0 hb0 (goodAll_pair hS ha hbf)
    unfold prodS at pf
    simp only [rowInf, row, List.map_cons, List.prod_cons] at ih ⊢
    rw [Finset.prod_mul_distrib]
    calc hInf a b * (List.map (hInf a ·) rest).prod *
          ((∏ p ∈ S, hilbert a b p) * ∏ p ∈ S, (List.map (hilbert a · p) rest).prod)
        = (hInf a b * ∏ p ∈ S, hilbert a b p) *
          ((List.map (hInf a ·) rest).prod * ∏ p ∈ S, (List.map (hilbert a · p) rest).prod) := by ring
      _ = 1 := by rw [pf, ih, one_mul]

/-- **The product formula for the Hasse invariant.** -/
theorem hasse_formula {S : Finset ℕ} {f : List ℤ} (hS : GoodAll S f) (hf : ∀ a ∈ f, a ≠ 0) :
    ∀ g : List ℤ, (∀ a ∈ g, a ∈ f) → hasseInf g * ∏ p ∈ S, hasse g p = 1
  | [], _ => by simp [hasseInf, hasse]
  | a :: rest, h => by
    have ih := hasse_formula hS hf rest fun x hx => h x (List.mem_cons_of_mem _ hx)
    have haf := h a List.mem_cons_self
    have hr := row_formula hS (hf a haf) haf rest fun x hx => ⟨h x (List.mem_cons_of_mem _ hx),
      hf x (h x (List.mem_cons_of_mem _ hx))⟩
    simp only [hasseInf, hasse_cons, Finset.prod_mul_distrib]
    calc rowInf a rest * hasseInf rest * ((∏ p ∈ S, row a rest p) * ∏ p ∈ S, hasse rest p)
        = (rowInf a rest * ∏ p ∈ S, row a rest p) * (hasseInf rest * ∏ p ∈ S, hasse rest p) := by ring
      _ = 1 := by rw [hr, ih, one_mul]

/-! ## The real invariants as functions of `s₋` -/

theorem negs_cons (a : ℤ) (rest : List ℤ) : negs (a :: rest) = (if a < 0 then 1 else 0) + negs rest := by
  by_cases h : a < 0
  · simp [negs, signs, List.filter_cons, h, Nat.add_comm]
  · simp [negs, signs, List.filter_cons, h]

theorem rowInf_eq (a : ℤ) : ∀ rest : List ℤ, rowInf a rest = if a < 0 then (-1) ^ negs rest else 1
  | [] => by simp [rowInf, negs, signs]
  | b :: rest => by
    have ih := rowInf_eq a rest
    simp only [rowInf, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, negs_cons]
    unfold hInf
    by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> simp [ha, hb, pow_add]

theorem choose_succ_two (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]

/-- **The real Hasse invariant is `(−1)^{C(s₋, 2)}`.** -/
theorem hasseInf_eq : ∀ f : List ℤ, hasseInf f = (-1) ^ (negs f).choose 2
  | [] => by simp [hasseInf, negs, signs]
  | a :: rest => by
    have ih := hasseInf_eq rest
    rw [hasseInf, ih, rowInf_eq, negs_cons]
    by_cases ha : a < 0
    · simp only [ha, ite_true]
      rw [add_comm 1, choose_succ_two, pow_add, mul_comm]
    · simp [ha]

theorem disc_eq (f : List ℤ) : disc f = f.prod := by
  simp only [disc, List.prod_eq_foldl]

/-- **The sign of the discriminant is `(−1)^{s₋}`.** -/
theorem disc_neg_iff : ∀ f : List ℤ, (∀ a ∈ f, a ≠ 0) → (f.prod < 0 ↔ negs f % 2 = 1)
  | [], _ => by simp [negs, signs]
  | a :: rest, h => by
    have ih := disc_neg_iff rest fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h a List.mem_cons_self
    have hr : rest.prod ≠ 0 := List.prod_ne_zero fun h0 => (h 0 (List.mem_cons_of_mem _ h0)) rfl
    rw [List.prod_cons, negs_cons]
    rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hr with h2 | h2
    · have : ¬ a * rest.prod < 0 := not_lt.mpr (mul_pos_of_neg_of_neg h1 h2).le
      simp only [h1, ite_true, this, false_iff]
      have := ih.mp h2
      omega
    · have : a * rest.prod < 0 := mul_neg_of_neg_of_pos h1 h2
      simp only [h1, ite_true, this, true_iff]
      have := mt ih.mpr (not_lt.mpr h2.le)
      omega
    · have : a * rest.prod < 0 := mul_neg_of_pos_of_neg h1 h2
      simp only [not_lt.mpr h1.le, ite_false, this, true_iff, zero_add]
      exact ih.mp h2
    · have : ¬ a * rest.prod < 0 := not_lt.mpr (mul_pos h1 h2).le
      simp only [not_lt.mpr h1.le, ite_false, this, false_iff, zero_add]
      exact mt ih.mpr (not_lt.mpr h2.le)

/-- `C(n, 2)` is odd exactly when `n ≡ 2, 3 (mod 4)`. -/
theorem choose_two_parity : ∀ n : ℕ, n.choose 2 % 2 = if n % 4 = 2 ∨ n % 4 = 3 then 1 else 0
  | 0 => by simp
  | n + 1 => by
    have ih := choose_two_parity n
    rw [choose_succ_two]
    split_ifs at ih ⊢ <;> omega

theorem neg_one_pow_eq {m n : ℕ} (h : (-1 : ℤ) ^ m = (-1) ^ n) : m % 2 = n % 2 := by
  rcases Nat.even_or_odd m with hm | hm <;> rcases Nat.even_or_odd n with hn | hn
  · rw [Nat.even_iff.mp hm, Nat.even_iff.mp hn]
  · rw [hm.neg_one_pow, hn.neg_one_pow] at h; norm_num at h
  · rw [hm.neg_one_pow, hn.neg_one_pow] at h; norm_num at h
  · rw [Nat.odd_iff.mp hm, Nat.odd_iff.mp hn]

/-! ## The determination modulo 4, its sharpness, and the window -/

/-- **The local data at the finite places determine `s₋` modulo 4**, in every rank. -/
@[gaimua_req "GM-TGD-004"]
theorem local_data_mod4 (f g : List ℤ) (hf : ∀ a ∈ f, a ≠ 0) (hg : ∀ a ∈ g, a ≠ 0) {S : Finset ℕ}
    (hS : GoodAll S (f ++ g)) (hloc : ∀ p ∈ S, localAt f p = localAt g p) : negs f % 4 = negs g % 4 := by
  have hfg : ∀ a ∈ f ++ g, a ≠ 0 := fun a ha => (List.mem_append.mp ha).elim (hf a) (hg a)
  have hF := hasse_formula hS hfg f fun a ha => List.mem_append_left _ ha
  have hG := hasse_formula hS hfg g fun a ha => List.mem_append_right _ ha
  have hH : ∀ p ∈ S, hasse f p = hasse g p := fun p hp => by
    have := hloc p hp; simp only [localAt, Prod.mk.injEq] at this; exact this.2.2
  have hQ : ∀ p ∈ S, sqClass (disc f) p = sqClass (disc g) p := fun p hp => by
    have := hloc p hp; simp only [localAt, Prod.mk.injEq] at this; exact this.2.1
  -- the real Hasse invariants agree
  rw [Finset.prod_congr rfl hH] at hF
  have hP : (∏ p ∈ S, hasse g p) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hG; exact zero_ne_one hG
  have hinf : hasseInf f = hasseInf g := mul_right_cancel₀ hP (hF.trans hG.symm)
  rw [hasseInf_eq, hasseInf_eq] at hinf
  have hc := neg_one_pow_eq hinf
  -- the discriminants have the same sign
  have hdf : disc f ≠ 0 := by rw [disc_eq]; exact List.prod_ne_zero fun h0 => hf 0 h0 rfl
  have hdg : disc g ≠ 0 := by rw [disc_eq]; exact List.prod_ne_zero fun h0 => hg 0 h0 rfl
  have good_d : ∀ (d : ℤ), (∀ p : ℕ, p.Prime → (p : ℤ) ∣ d → p ∈ S) → Good S d (-1) := fun d hd =>
    ⟨hS.1, hS.2.1, hd, fun p hp h => absurd h (not_dvd_neg_one p hp)⟩
  have hdivF : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ disc f → p ∈ S := by
    intro p hp hd
    rw [disc_eq] at hd
    obtain ⟨a, ha, hpa⟩ := (Int.prime_iff_natAbs_prime.mpr (show ((p : ℤ)).natAbs.Prime by simpa using hp)).exists_mem_multiset_dvd
      (s := (f : Multiset ℤ)) (by simpa using hd)
    exact hS.2.2 a (List.mem_append_left _ (Multiset.mem_coe.mp ha)) p hp hpa
  have hdivG : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ disc g → p ∈ S := by
    intro p hp hd
    rw [disc_eq] at hd
    obtain ⟨a, ha, hpa⟩ := (Int.prime_iff_natAbs_prime.mpr (show ((p : ℤ)).natAbs.Prime by simpa using hp)).exists_mem_multiset_dvd
      (s := (g : Multiset ℤ)) (by simpa using hd)
    exact hS.2.2 a (List.mem_append_right _ (Multiset.mem_coe.mp ha)) p hp hpa
  have pf1 := product_formula hdf (by norm_num) (good_d _ hdivF)
  have pf2 := product_formula hdg (by norm_num) (good_d _ hdivG)
  unfold prodS at pf1 pf2
  rw [Finset.prod_congr rfl fun p hp => hilbert_neg_one_of_sqClass p (hS.1 p hp) hdf hdg (hQ p hp)] at pf1
  have hQ0 : (∏ p ∈ S, hilbert (disc g) (-1) p) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at pf2; exact zero_ne_one pf2
  have hinfd : hInf (disc f) (-1) = hInf (disc g) (-1) := mul_right_cancel₀ hQ0 (pf1.trans pf2.symm)
  have hsign : (disc f < 0 ↔ disc g < 0) := by
    unfold hInf at hinfd
    have e : (-1 : ℤ) < 0 := by norm_num
    simp only [e, and_true] at hinfd
    by_cases h1 : disc f < 0 <;> by_cases h2 : disc g < 0 <;> simp only [h1, h2, ite_true, ite_false] at hinfd ⊢ <;>
      norm_num at hinfd
  rw [disc_eq, disc_eq, disc_neg_iff f hf, disc_neg_iff g hg] at hsign
  have hpar : negs f % 2 = negs g % 2 := by omega
  have e1 := choose_two_parity (negs f)
  have e2 := choose_two_parity (negs g)
  split_ifs at e1 e2 <;> omega

/-- **Sharpness: the finite places never see more than `s₋ mod 4`.** -/
@[gaimua_req "GM-TGD-004"]
theorem mod4_sharp : (∀ p : ℕ, p.Prime → localAt [1, 1, 1, 1] p = localAt [-1, -1, -1, -1] p) ∧
    negs [1, 1, 1, 1] = 0 ∧ negs [-1, -1, -1, -1] = 4 := by
  refine ⟨fun p hp => ?_, by decide, by decide⟩
  have hd : disc [-1, -1, -1, -1] = disc [1, 1, 1, 1] := by decide
  have h11 : hilbert 1 1 p * hilbert 1 1 p = 1 := by
    by_cases h2 : p = 2
    · subst h2; decide
    · rw [hilbert_trivial p hp h2 (not_dvd_one p hp) (not_dvd_one p hp)]; norm_num
  have hmm : hilbert (-1) (-1) p * hilbert (-1) (-1) p = 1 := by
    by_cases h2 : p = 2
    · subst h2; decide
    · rw [hilbert_trivial p hp h2 (not_dvd_neg_one p hp) (not_dvd_neg_one p hp)]; norm_num
  have hx : ∀ x : ℤ, hilbert x x p * hilbert x x p = 1 → hasse [x, x, x, x] p = 1 := by
    intro x hx
    simp only [hasse_cons, row, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    simp only [hasse]
    calc _ = (hilbert x x p * hilbert x x p) * (hilbert x x p * hilbert x x p) *
          (hilbert x x p * hilbert x x p) := by ring
      _ = 1 := by rw [hx]; norm_num
  simp only [localAt, hd, hx 1 h11, hx (-1) hmm]
  rfl

/-- **The window.** If `s₋ ≡ 0 (mod 4)` on `w ++ u`, every entry of `w` is positive and `u` has rank at most 3, then
every entry of `u` is positive. -/
@[gaimua_req "GM-TGD-004"]
theorem window_definite (w u : List ℤ) (hw : ∀ a ∈ w, 0 < a) (hu : u.length ≤ 3)
    (h : negs (w ++ u) % 4 = 0) : negs u = 0 := by
  have hw0 : negs w = 0 := by
    simp only [negs, signs, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq, not_lt]
    exact fun a ha => (hw a ha).le
  have hadd : negs (w ++ u) = negs w + negs u := by simp [negs, signs, List.filter_append]
  have hle := negs_le u
  omega

/-- **Nonempty instance of `local_data_mod4`**, with forms that differ: `⟨1, 1, 1, 1⟩` and `⟨−1, −1, −1, −1⟩` over
`S = {2}` (no prime divides an entry). -/
theorem local_data_nonvacuous : negs [1, 1, 1, 1] % 4 = negs [-1, -1, -1, -1] % 4 :=
  local_data_mod4 [1, 1, 1, 1] [-1, -1, -1, -1] (by decide) (by decide) (S := {2})
    ⟨fun p hp => by simp at hp; subst hp; exact Nat.prime_two, by simp, fun a ha p hp hd => by
      simp at ha
      rcases ha with rfl | rfl
      · exact absurd hd (not_dvd_one p hp)
      · exact absurd hd (not_dvd_neg_one p hp)⟩
    fun p hp => mod4_sharp.1 p (by simp at hp; subst hp; exact Nat.prime_two)

/-- **Nonempty instance of `window_definite`.** -/
theorem window_nonvacuous : negs [2, 3, 5] = 0 := window_definite [1] [2, 3, 5] (by decide) (by decide) (by decide)

end GaiMua.Base.ModFour
