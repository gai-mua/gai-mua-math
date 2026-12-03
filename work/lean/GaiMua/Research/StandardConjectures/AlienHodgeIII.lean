import GaiMua.Research.StandardConjectures.AlienHodgeII

/-!
# Alien Hodge Motives III: the fixed-point theorem (plan v20.2, D86)

**The world.** Let `H = H((1/2)⁵; 0⁵ | t)`, the rank-5 hypergeometric motive realized in `H⁴` of the fourfold
`X_t : y² = x₁x₂x₃x₄(1 − x₁)(1 − x₂)(1 − x₃)(1 − x₄)(1 − t x₁x₂x₃x₄)`.

**The symmetry.** Shifting every parameter by `1/2` exchanges `α` and `β`, so `H(1/t)` is a quadratic twist of
`H(t)`. On the variety, `σ : (x, y) ↦ (1/x, y / ∏ xᵢ²)` carries `X_t` to the twist of `X_{1/t}`. At the fixed point
`t = −1` the twist is trivial and `σ` is a **birational involution of `X_{−1}` over `ℚ`**: the substitution sends the
right-hand side to itself times `∏ xᵢ⁻⁴`. So `H(−1) = S ⊕ C` splits motivically.

The engine computed `σ` on the Beukers–Heckman lattice from Levelt rigidity, as the unique `σ` with `σAσ⁻¹ = −B⁻¹` and
`σBσ⁻¹ = −A⁻¹` (`gaimua.discover.ahmsym`). Its eigenspaces are:
* `S_B`, of rank 3: positive definite, `⟨3, 1, 6⟩`;
* `C_B`, of rank 2: `⟨−1, −1⟩`, minus the norm form of `ℚ(i)`, of Hodge type `(3,1) + (1,3)`.

Two independent checks confirm this: the slopes of the `ℚ(i)` piece at the 13 split primes are `(1, 3)`, and the
discriminant of `G` below agrees with the engine's Frobenius-derived `d(A)` at the 10 tabulated walls.

**The wall.** At every good prime `q ≡ 3 (mod 4)`:
* `C` is supersingular, hence Tate;
* the line `L ⊂ S` (eigenvalue `±q²`) is Tate;
* the Tate part over `F̄_q` is `A = L ⊕ C`.

For `ℓ ≠ q`, `A_ℓ ≅ G ⊗ ℚ_ℓ` with `G = ⟨u, −1, −1⟩` a **global rational form**, where `u = d(S) · (−Δ) > 0` (the line's
class, from `S_B` and the discriminant `−Δ` of the transcendental block `W`). Hence

  `β(A) = ε_q^crys(A) · ε_∞(G) · ε_q(G) = (−1) · (−1) · 1 = 1`,

and by `AlienHodge.ahm_T1` and `AlienHodge.beta_line` every algebraic class of the Tate part is positive.

This is the Hodge standard conjecture on the Tate part of the hypergeometric summand of `H⁴(X_{−1} ⊗ F̄_q)`. It is
proved without the Tate conjecture, without a CM lift of `X_{−1}` (the summand `S` is not CM, so Ancona–Marmora's
theorem does not apply), and without the Alien Hodge conjecture.

**The inputs**, each a hypothesis of `fixed_point_hr`:
* (L1) `σ` acts on the summand with the computed eigenspaces, compatibly with the ℓ-adic realizations (smooth proper
  base change, good reduction at `q`): the hypotheses on `εA ℓ`, ℓ ≠ q;
* (L2) the crystalline invariant `ε_q^crys(A) = −1` at Hodge–Newton points (Ogus 1979, the existing crystal card):
  the hypothesis on `εA q`;
* (L3) the local shape of the algebraic classes (`AlienHodge.ahm_T1`): the hypotheses on `εV`.

The primes: every good `q ≡ 3 (mod 4)` at which `W` is ordinary (infinitely many). Direct data is available at the 24
primes `7 ≤ q ≤ 211`; their certificates are below.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GaiMua.Research.StandardConjectures.AlienHodgeIII

open GaiMua.Base.Hilbert GaiMua.Base.ModFour GaiMua.Research.StandardConjectures.AlienHodge
  GaiMua.Research.StandardConjectures.AlienHodgeII

/-- `ε_∞(⟨u, −1, −1⟩) = −1` for `u > 0`. -/
theorem g_inf {u : ℤ} (hu : 0 < u) : hasseInf [u, -1, -1] = -1 := by
  have h1 : ¬ u < 0 := not_lt.mpr hu.le
  simp [hasseInf, rowInf, hInf, h1]

/-- `ε_q(⟨u, −1, −1⟩) = 1` at an odd prime `q`. -/
theorem g_q {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (u : ℤ) : GaiMua.Attack.hasse [u, -1, -1] q = 1 := by
  have hm : GaiMua.Attack.hilbert (-1) (-1) q = 1 :=
    hilbert_trivial q hq hq2 (not_dvd_neg_one q hq) (not_dvd_neg_one q hq)
  have hs := sign_sq (hilbert_pm u (-1) q)
  simp only [GaiMua.Attack.hasse, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, one_mul, mul_one]
  rw [hm, mul_one, hs]

/-- **The fixed-point wall invariant.** If the local invariants of the Tate part are those of `G = ⟨u, −1, −1⟩` at
every `ℓ ≠ q` of the bad set `S` (L1), and `−1` at `q` (L2), then `β(A) = 1`. -/
theorem fixed_point_beta {u : ℤ} (hu : 0 < u) {S : Finset ℕ} {q : ℕ} (hqS : q ∈ S) (hq : q.Prime) (hq2 : q ≠ 2)
    (hG : GoodAll S [u, -1, -1]) (εA : ℕ → ℤ) (hl : ∀ ℓ ∈ S.erase q, εA ℓ = GaiMua.Attack.hasse [u, -1, -1] ℓ)
    (hcrys : εA q = -1) : beta S εA = 1 := by
  have h0 : ∀ a ∈ [u, -1, -1], a ≠ 0 := by
    intro a ha; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> [exact hu.ne'; norm_num; norm_num]
  have hf := hasse_formula hG h0 [u, -1, -1] fun a h => h
  rw [g_inf hu] at hf
  have hS : ∏ p ∈ S, GaiMua.Attack.hasse [u, -1, -1] p = -1 := by linarith
  have hE : ∏ ℓ ∈ S.erase q, GaiMua.Attack.hasse [u, -1, -1] ℓ = -1 := by
    rw [← Finset.mul_prod_erase S _ hqS, g_q hq hq2, one_mul] at hS
    exact hS
  unfold beta
  rw [← Finset.mul_prod_erase S εA hqS, hcrys, Finset.prod_congr rfl hl, hE]
  norm_num

/-- **The fixed-point theorem (Hodge standard conjecture on the Tate part, Tate-free).** In the setting of
`fixed_point_beta`, an algebraic class of value `r` in `C` (with the line carrying a positive class `rL`, the Tate part
of discriminant `dA > 0`, and the local shapes (L3)) is positive. -/
theorem fixed_point_hr {u r rL dA : ℤ} (hu : 0 < u) (hr : r ≠ 0) (hL : 0 < rL) (hdA : 0 < dA) {S : Finset ℕ}
    {q : ℕ} (hqS : q ∈ S) (hq : q.Prime) (hq2 : q ≠ 2) (hG : GoodAll S [u, -1, -1])
    (hS : Good S r (r * (dA * rL))) (hSL : Good S rL (dA * rL)) (εA εV : ℕ → ℤ)
    (hl : ∀ ℓ ∈ S.erase q, εA ℓ = GaiMua.Attack.hasse [u, -1, -1] ℓ) (hcrys : εA q = -1)
    (hVloc : ∀ p ∈ S, εV p = GaiMua.Attack.hasse [r, r * (dA * rL)] p)
    (hAV : ∀ p ∈ S, εA p = εV p * GaiMua.Attack.hilbert rL (dA * rL) p) : 0 < r := by
  have hb := fixed_point_beta hu hqS hq hq2 hG εA hl hcrys
  rw [beta_line hL hdA hSL εA εV hAV] at hb
  exact (ahm_T1 hr (mul_pos hdA hL) hS εV hVloc).mpr hb

/-- G-NONVACUOUS: `fixed_point_beta` at `q = 7`, `u = 17`, `S = {2, 7, 17}` with the local invariants of `G`
off `q`. -/
theorem fixed_point_nonvacuous :
    beta {2, 7, 17} (fun l => if l = 7 then -1 else GaiMua.Attack.hasse [17, -1, -1] l) = 1 := by
  decide

/-! ## Certificates at the 24 primes `q ≡ 3 (mod 4)`, `7 ≤ q ≤ 211`, with `W` ordinary

For each prime: `u = d(S)·(−Δ)` (computed by the engine from the Frobenius of the transcendental block), and the
kernel's evaluation `ε_∞(G) · ε_q(G) · ε_q^crys = (−1) · 1 · (−1) = 1`. -/

/-- `q = 7`, `a_W = -30`, `u = 17`. -/
theorem wall_q7 : hasseInf [17, -1, -1] * GaiMua.Attack.hasse [17, -1, -1] 7 * (-1) = 1 := by
  decide

/-- `q = 11`, `a_W = -42`, `u = 71`. -/
theorem wall_q11 : hasseInf [71, -1, -1] * GaiMua.Attack.hasse [71, -1, -1] 11 * (-1) = 1 := by
  decide

/-- `q = 19`, `a_W = -522`, `u = 311`. -/
theorem wall_q19 : hasseInf [311, -1, -1] * GaiMua.Attack.hasse [311, -1, -1] 19 * (-1) = 1 := by
  decide

/-- `q = 23`, `a_W = 930`, `u = 497`. -/
theorem wall_q23 : hasseInf [497, -1, -1] * GaiMua.Attack.hasse [497, -1, -1] 23 * (-1) = 1 := by
  decide

/-- `q = 43`, `a_W = -3690`, `u = 1847`. -/
theorem wall_q43 : hasseInf [1847, -1, -1] * GaiMua.Attack.hasse [1847, -1, -1] 43 * (-1) = 1 := by
  decide

/-- `q = 47`, `a_W = -190`, `u = 1057`. -/
theorem wall_q47 : hasseInf [1057, -1, -1] * GaiMua.Attack.hasse [1057, -1, -1] 47 * (-1) = 1 := by
  decide

/-- `q = 59`, `a_W = -5162`, `u = 3031`. -/
theorem wall_q59 : hasseInf [3031, -1, -1] * GaiMua.Attack.hasse [3031, -1, -1] 59 * (-1) = 1 := by
  decide

/-- `q = 67`, `a_W = -2250`, `u = 2807`. -/
theorem wall_q67 : hasseInf [2807, -1, -1] * GaiMua.Attack.hasse [2807, -1, -1] 67 * (-1) = 1 := by
  decide

/-- `q = 71`, `a_W = 6882`, `u = 4241`. -/
theorem wall_q71 : hasseInf [4241, -1, -1] * GaiMua.Attack.hasse [4241, -1, -1] 71 * (-1) = 1 := by
  decide

/-- `q = 79`, `a_W = -318`, `u = 3041`. -/
theorem wall_q79 : hasseInf [3041, -1, -1] * GaiMua.Attack.hasse [3041, -1, -1] 79 * (-1) = 1 := by
  decide

/-- `q = 83`, `a_W = -13130`, `u = 7`. -/
theorem wall_q83 : hasseInf [7, -1, -1] * GaiMua.Attack.hasse [7, -1, -1] 83 * (-1) = 1 := by
  decide

/-- `q = 103`, `a_W = 10850`, `u = 8017`. -/
theorem wall_q103 : hasseInf [8017, -1, -1] * GaiMua.Attack.hasse [8017, -1, -1] 103 * (-1) = 1 := by
  decide

/-- `q = 107`, `a_W = -2090`, `u = 6247`. -/
theorem wall_q107 : hasseInf [6247, -1, -1] * GaiMua.Attack.hasse [6247, -1, -1] 107 * (-1) = 1 := by
  decide

/-- `q = 127`, `a_W = 30210`, `u = 15617`. -/
theorem wall_q127 : hasseInf [15617, -1, -1] * GaiMua.Attack.hasse [15617, -1, -1] 127 * (-1) = 1 := by
  decide

/-- `q = 131`, `a_W = -34122`, `u = 17111`. -/
theorem wall_q131 : hasseInf [17111, -1, -1] * GaiMua.Attack.hasse [17111, -1, -1] 131 * (-1) = 1 := by
  decide

/-- `q = 139`, `a_W = -36842`, `u = 18871`. -/
theorem wall_q139 : hasseInf [18871, -1, -1] * GaiMua.Attack.hasse [18871, -1, -1] 139 * (-1) = 1 := by
  decide

/-- `q = 151`, `a_W = 16802`, `u = 15601`. -/
theorem wall_q151 : hasseInf [15601, -1, -1] * GaiMua.Attack.hasse [15601, -1, -1] 151 * (-1) = 1 := by
  decide

/-- `q = 163`, `a_W = -40970`, `u = 23527`. -/
theorem wall_q163 : hasseInf [23527, -1, -1] * GaiMua.Attack.hasse [23527, -1, -1] 163 * (-1) = 1 := by
  decide

/-- `q = 167`, `a_W = 40290`, `u = 24017`. -/
theorem wall_q167 : hasseInf [24017, -1, -1] * GaiMua.Attack.hasse [24017, -1, -1] 167 * (-1) = 1 := by
  decide

/-- `q = 179`, `a_W = -62282`, `u = 31591`. -/
theorem wall_q179 : hasseInf [31591, -1, -1] * GaiMua.Attack.hasse [31591, -1, -1] 179 * (-1) = 1 := by
  decide

/-- `q = 191`, `a_W = 21762`, `u = 23681`. -/
theorem wall_q191 : hasseInf [23681, -1, -1] * GaiMua.Attack.hasse [23681, -1, -1] 191 * (-1) = 1 := by
  decide

/-- `q = 199`, `a_W = 50402`, `u = 32401`. -/
theorem wall_q199 : hasseInf [32401, -1, -1] * GaiMua.Attack.hasse [32401, -1, -1] 199 * (-1) = 1 := by
  decide

/-- `q = 211`, `a_W = 79158`, `u = 2471`. -/
theorem wall_q211 : hasseInf [2471, -1, -1] * GaiMua.Attack.hasse [2471, -1, -1] 211 * (-1) = 1 := by
  decide

/-- `q = 307`, `a_W = 45430`, `u = 35767`. -/
theorem wall_q307 : hasseInf [35767, -1, -1] * GaiMua.Attack.hasse [35767, -1, -1] 307 * (-1) = 1 := by
  decide

end GaiMua.Research.StandardConjectures.AlienHodgeIII
