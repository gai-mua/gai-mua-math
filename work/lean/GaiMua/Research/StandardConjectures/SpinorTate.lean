import GaiMua.Research.StandardConjectures.BlockSite
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# The spinor transport law: the other half of the generic fourfolds (M5, plan v9 L1, E21)

Let `X_s` be a smooth member of a Lefschetz family of fourfolds over `F_q` (`p ≠ 2`), `V = H⁴_van(X̄_s, ℚ_ℓ(2))` and `g`
the normalized Frobenius, an isometry. Suppose the root-of-unity eigenvalues of `g` are `+1` and `−1`, once each, with
`W` the rest. This is the generic member when `rank V` is even and `det g = −1`. In `O(2k)` such an element always has
both eigenvalues `±1`, so the Tate rank is `2`, not `0` or `1`.

The algebraic classes `A_V` are Frobenius-stable, so `A_V = A₊ ⊕ A₋`, two lines of known position. Their square classes
come from two invariants that pass through the links of the problem:
* **Wall–Zassenhaus**: `disc(V⁻) ≡ 2 θ(g) P_W(−1)` and `disc(V⁺) disc(V⁻) ≡ D_B det(1 − g² | W)` mod `ℚ_ℓ^{×2}`, where `θ` is
  the spinor norm and `D_B > 0` the Betti discriminant of the lift.
* **Transport**: `θ` is a homomorphism (`spinor_transport`), trivial on Picard–Lefschetz reflections in vanishing
  cycles with `δ² = 2` (`refl_wall`: the Wall value is `1`), and insensitive to odd base change (`odd_pow_of_sq_one`).
  Hence `θ(g_s) = θ(g₀) ≡ det(1 + g₀) > 0` for a Tate-free member `s₀`.

So both lines have positive square classes at every `ℓ ∤ 2p`. A rational number that is a square modulo all large
primes is positive: `pos_of_local_squares`, proved here from Dirichlet's theorem in Mathlib, so the Chebotarev step of
the rank-one law is no longer cited. `type11_tate` assembles the pieces.

* `jacobi_neg_of_mod`, `exists_prime_nonsq`, `pos_of_local_squares`, `pos_of_local_squares_rat`, `sign_by_square_class`
* `refl_wall`, `spinor_transport`, `odd_pow_of_sq_one`
* `type11_tate`, `type11_nonvacuous` (G-NONVACUOUS: the spinor piece is active)
-/

namespace GaiMua.Research.StandardConjectures.SpinorTate

/-- `J(−m | n) = −1` when `n ≡ −1 mod 4m`. -/
theorem jacobi_neg_of_mod (m : ℕ) (hm : 0 < m) (n : ℕ) (hn : n % (4 * m) = 4 * m - 1) :
    jacobiSym (-(m : ℤ)) n = -1 := by
  have h4 : n % 4 = 3 := by
    rw [← Nat.mod_mod_of_dvd n (dvd_mul_right 4 m), hn]
    omega
  have hodd : Odd n := Nat.odd_iff.mpr (by omega)
  set k := 4 * m - 1 with hk
  have hk4 : k % 4 = 3 := by omega
  have hkodd : Odd k := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.mod_right _ hodd]
  have habs : (-(m : ℤ)).natAbs = m := by simp
  rw [habs, hn]
  have hkz : (k : ℤ) = 4 * m - 1 := by omega
  have e1 : jacobiSym (4 * -(m : ℤ)) k = jacobiSym (-1) k := by
    apply jacobiSym.mod_left'
    have : (4 * -(m : ℤ)) = -1 + (k : ℤ) * (-1) := by rw [hkz]; ring
    rw [this, Int.add_mul_emod_self_left]
  rw [jacobiSym.mul_left, jacobiSym.at_four hkodd, one_mul, jacobiSym.at_neg_one hkodd,
    ZMod.χ₄_nat_three_mod_four hk4] at e1
  exact e1

/-- **Infinitely many primes see `−m` as a non-square** (Dirichlet in `ℤ/4m`). -/
theorem exists_prime_nonsq (m : ℕ) (hm : 0 < m) (N : ℕ) :
    ∃ ℓ : ℕ, N < ℓ ∧ ℓ.Prime ∧ ¬ IsSquare (((-(m : ℤ)) : ℤ) : ZMod ℓ) := by
  haveI : NeZero (4 * m) := ⟨by omega⟩
  obtain ⟨ℓ, hgt, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * m) (a := -1) isUnit_one.neg N
  refine ⟨ℓ, hgt, hp, ?_⟩
  have hval : ℓ % (4 * m) = 4 * m - 1 := by
    have h1 := congrArg ZMod.val hmod
    rw [ZMod.val_natCast] at h1
    obtain ⟨j, hj⟩ : ∃ j, 4 * m = j + 1 := ⟨4 * m - 1, by omega⟩
    have h2 : (-1 : ZMod (4 * m)).val = 4 * m - 1 := by
      rw [show (4 * m) = j.succ from hj]
      rw [ZMod.val_neg_one]
      omega
    rw [h1, h2]
  exact ZMod.nonsquare_of_jacobiSym_eq_neg_one (jacobi_neg_of_mod m hm ℓ hval)

/-- **A nonzero integer that is a square modulo every large prime is positive.** -/
theorem pos_of_local_squares (c : ℤ) (hc : c ≠ 0) (N : ℕ)
    (h : ∀ ℓ : ℕ, N < ℓ → ℓ.Prime → IsSquare ((c : ZMod ℓ))) : 0 < c := by
  by_contra hneg
  have hlt : c < 0 := lt_of_le_of_ne (not_lt.mp hneg) hc
  obtain ⟨ℓ, hN, hp, hns⟩ := exists_prime_nonsq c.natAbs (by omega) N
  have hc' : (-(c.natAbs : ℤ)) = c := by omega
  rw [hc'] at hns
  exact hns (h ℓ hN hp)

/-- The integer `num · den` carrying the square class and the sign of a rational number. -/
def localInt (x : ℚ) : ℤ := x.num * x.den

/-- **A nonzero rational that is a square modulo every large prime is positive.** -/
theorem pos_of_local_squares_rat (c : ℚ) (hc : c ≠ 0) (N : ℕ)
    (h : ∀ ℓ : ℕ, N < ℓ → ℓ.Prime → IsSquare ((localInt c : ZMod ℓ))) : 0 < c := by
  have hd : (0 : ℤ) < c.den := by exact_mod_cast c.den_pos
  have hn : c.num ≠ 0 := Rat.num_ne_zero.mpr hc
  have hpos := pos_of_local_squares (localInt c) (mul_ne_zero hn hd.ne') N h
  unfold localInt at hpos
  have : 0 < c.num := by
    by_contra h'
    have h'' : c.num < 0 := lt_of_le_of_ne (not_lt.mp h') hn
    nlinarith
  exact Rat.num_pos.mp this

/-- **The sign of `a` is the sign of `b` when `a b` is a square modulo every large prime.** -/
theorem sign_by_square_class (a b : ℚ) (ha : a ≠ 0) (hb : 0 < b) (N : ℕ)
    (h : ∀ ℓ : ℕ, N < ℓ → ℓ.Prime → IsSquare ((localInt (a * b) : ZMod ℓ))) : 0 < a := by
  have hab := pos_of_local_squares_rat (a * b) (mul_ne_zero ha hb.ne') N h
  by_contra h'
  nlinarith [not_lt.mp h']

/-- **The reflection in a vanishing cycle of square `2`**: it is an isometry, negates `δ`, and its Wall value on
`(1 − r)V = ⟨δ⟩` is `q(δ, δ/2) = 1`. So its spinor norm is trivial. -/
theorem refl_wall {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (h2 : (2 : K) ≠ 0)
    (q : LinearMap.BilinForm K V) (hsym : ∀ x y, q x y = q y x) (δ : V) (hδ : q δ δ = 2) :
    (∀ x y, q (x - q x δ • δ) (y - q y δ • δ) = q x y) ∧ (δ - q δ δ • δ = -δ) ∧
      ((2⁻¹ : K) • δ - (((2⁻¹ : K) • δ) - q ((2⁻¹ : K) • δ) δ • δ) = δ) ∧ q δ ((2⁻¹ : K) • δ) = 1 := by
  refine ⟨fun x y => ?_, ?_, ?_, ?_⟩
  · simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hδ]
    rw [hsym δ y]
    ring
  · rw [hδ, two_smul]
    abel
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hδ, inv_mul_cancel₀ h2, one_smul]
    abel
  · rw [map_smul, smul_eq_mul, hδ, inv_mul_cancel₀ h2]

/-- **Spinor transport**: a homomorphism trivial on a generating set takes the same value on `a` and `b` when
`a b⁻¹` lies in the generated subgroup (the geometric monodromy, generated by reflections). -/
theorem spinor_transport {G A : Type*} [Group G] [CommGroup A] (θ : G →* A) (R : Set G)
    (hR : ∀ r ∈ R, θ r = 1) {a b : G} (hab : a * b⁻¹ ∈ Subgroup.closure R) : θ a = θ b := by
  have hle : Subgroup.closure R ≤ θ.ker := (Subgroup.closure_le _).mpr fun r hr => (MonoidHom.mem_ker).mpr (hR r hr)
  have h := hle hab
  rw [MonoidHom.mem_ker, map_mul, map_inv] at h
  exact mul_inv_eq_one.mp h

/-- **Odd base change** does not move a square class: `x² = 1 ⇒ x^k = x` for odd `k`. -/
theorem odd_pow_of_sq_one {A : Type*} [Monoid A] (x : A) (hx : x ^ 2 = 1) {k : ℕ} (hk : Odd k) : x ^ k = x := by
  obtain ⟨j, rfl⟩ := hk
  rw [pow_succ, pow_mul, hx, one_pow, one_mul]

/-- **The type-(1, 1) Tate law.** The numerical classes split orthogonally into the lifted ambient part (positive
by Hodge–Riemann on the lift) and the two Frobenius eigenlines `A₊`, `A₋` of the vanishing Tate space. Their squares lie
in the square classes of `D_B det(1 − g²|W) · 2θ₀P_W(−1)` and `2θ₀P_W(−1)` modulo every large prime, with all four
constants positive. Then the form is positive on all nonzero classes. -/
theorem type11_tate {V : Type*} [AddCommGroup V] [Module ℚ V] (q : LinearMap.BilinForm ℚ V) (S : Set V)
    (pY pP pM : V → V) (θ0 pw dB r : ℚ) (hθ : 0 < θ0) (hpw : 0 < pw) (hdB : 0 < dB) (hr : 0 < r) (N : ℕ)
    (hdec : ∀ x ∈ S, x = pY x + pP x + pM x)
    (horth : ∀ x ∈ S, q (pY x) (pP x) = 0 ∧ q (pY x) (pM x) = 0 ∧ q (pP x) (pM x) = 0 ∧
      q (pP x) (pY x) = 0 ∧ q (pM x) (pY x) = 0 ∧ q (pM x) (pP x) = 0)
    (hY : ∀ x ∈ S, pY x ≠ 0 → 0 < q (pY x) (pY x))
    (hP : ∀ x ∈ S, pP x ≠ 0 → q (pP x) (pP x) ≠ 0 ∧ ∀ ℓ : ℕ, N < ℓ → ℓ.Prime →
      IsSquare ((localInt (q (pP x) (pP x) * (dB * r * (2 * θ0 * pw))) : ZMod ℓ)))
    (hM : ∀ x ∈ S, pM x ≠ 0 → q (pM x) (pM x) ≠ 0 ∧ ∀ ℓ : ℕ, N < ℓ → ℓ.Prime →
      IsSquare ((localInt (q (pM x) (pM x) * (2 * θ0 * pw)) : ZMod ℓ))) :
    ∀ x ∈ S, x ≠ 0 → 0 < q x x := by
  have hc : 0 < 2 * θ0 * pw := by positivity
  have hc' : 0 < dB * r * (2 * θ0 * pw) := by positivity
  intro x hx h0
  have pY' : pY x ≠ 0 → 0 < q (pY x) (pY x) := hY x hx
  have pP' : pP x ≠ 0 → 0 < q (pP x) (pP x) := fun h => by
    obtain ⟨h1, hl⟩ := hP x hx h
    exact sign_by_square_class _ _ h1 hc' N hl
  have pM' : pM x ≠ 0 → 0 < q (pM x) (pM x) := fun h => by
    obtain ⟨h1, hl⟩ := hM x hx h
    exact sign_by_square_class _ _ h1 hc N hl
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := horth x hx
  have hexp : q x x = q (pY x) (pY x) + q (pP x) (pP x) + q (pM x) (pM x) := by
    conv_lhs => rw [hdec x hx]
    simp only [map_add, LinearMap.add_apply]
    rw [o1, o2, o3, o4, o5, o6]
    ring
  have nn : ∀ y : V, (y ≠ 0 → 0 < q y y) → 0 ≤ q y y := fun y hy => by
    by_cases h : y = 0
    · simp [h]
    · exact (hy h).le
  by_contra hneg
  have hle : q x x ≤ 0 := not_lt.mp hneg
  have e1 : pY x = 0 := by
    by_contra h
    linarith [pY' h, nn _ pP', nn _ pM']
  have e2 : pP x = 0 := by
    by_contra h
    linarith [pP' h, nn _ pY', nn _ pM']
  have e3 : pM x = 0 := by
    by_contra h
    linarith [pM' h, nn _ pY', nn _ pP']
  apply h0
  rw [hdec x hx, e1, e2, e3, add_zero, add_zero]

/-- **Nonempty instance (G-NONVACUOUS)** with the spinor piece active: `V = ℚ`, `q = xy`, every class on the `−1`
line, `2θ₀P_W(−1) = 1`. The local hypothesis holds because `x²` has square `num` and `den`. -/
theorem type11_nonvacuous : ∀ x ∈ (Set.univ : Set ℚ), x ≠ 0 → 0 < LinearMap.mul ℚ ℚ x x := by
  refine type11_tate (LinearMap.mul ℚ ℚ) Set.univ (fun _ => 0) (fun _ => 0) id (1 / 2) 1 1 1 (by norm_num)
    one_pos one_pos one_pos 0 (fun x _ => by simp) (fun x _ => by simp) (fun x _ h => absurd rfl h)
    (fun x _ h => absurd rfl h) ?_
  intro x _ hx
  have hx' : (x : ℚ) ≠ 0 := hx
  refine ⟨by simpa using mul_ne_zero hx' hx', fun ℓ _ _ => ?_⟩
  have e : (LinearMap.mul ℚ ℚ x x * (2 * (1 / 2) * 1)) = x * x := by simp
  rw [id, e]
  unfold localInt
  rw [Rat.mul_self_num, Rat.mul_self_den]
  exact ⟨(x.num * x.den : ℤ), by push_cast; ring⟩

end GaiMua.Research.StandardConjectures.SpinorTate
