import GaiMua.Research.StandardConjectures.ScalarB

/-!
# The cylinder scalar of hypersurface fourfolds: `λ = −d!` (M5, P4.7; computed in the kernel)

For a smooth hypersurface fourfold `Y ⊂ ℙ⁵` of degree `d ≤ 5` with Fano scheme of lines `F ⊂ G(2, 6)` (the zero locus
of `Sym^d S*`, dimension `7 − d`), `I = P(S|_F)` the universal line, `p : I → Y`, `q : I → F`, `α = q_* p^*` and
`g = σ₁`, the correspondence `α^t ∘ g^{5−d} ∘ α` acts on `H⁴_van(Y)` by a scalar `λ` (monodromy, Deligne). Its
Lefschetz trace is `T = ∫_I c₃(p^*T_Y − T_q) g^{5−d}` (excess intersection: the fibre of `I ×_F I → Y × Y` over the
diagonal is `I`), its trace on the span of the powers of `h` is `tr_h = (1/d) Σ_k ∫_F g^{5−d} q_*ζ^k q_*ζ^{4−k}`, so
`λ · b_van = T − tr_h`. Every term is a Schubert integral on `G(2, 6)`: with Chern roots `x₁, x₂` of `S*`,
`q_*ζ^m = h_{m−1}(x₁, x₂)`, `∫_F f = ∫_G f · Π_{i=0}^{d} (i x₁ + (d − i) x₂)`, `∫_G f = −½ [x₁⁵x₂⁵] f (x₁ − x₂)²`, and
`c₃(p^*T_Y − T_q) = Σ_{a+b+c=3} C(6,a) (−d)^b ζ^{a+b} (σ₁ − 2ζ)^c`.

The definitions below compute these integers (bivariate homogeneous polynomials as coefficient lists), and the kernel
evaluates them:

* `cylinder_scalar` — **`d·T − d·tr_h = −d! · d · b_van` for `d = 3, 4, 5`**, i.e. `λ = −6, −24, −120 = −d!`
  (`d = 3`: Beauville–Donagi's `q(αx) = −⟨x, x⟩` with `q(g) = 6`, a check). `λ ≠ 0` is the input `C-CYL` of the scalar
  bridge; for the quintic fourfold it was an open link (Shimada's theorem needs `d ≤ 4`).

The geometric reading of the numbers (Schubert calculus, the excess formula, monodromy) is literature; the numbers
themselves are kernel-checked.
-/

namespace GaiMua.Research.StandardConjectures.CylinderScalar

/-- Coefficient `i` (of `x₁^i x₂^{k−i}`). -/
def co (l : List ℤ) (i : ℕ) : ℤ := l.getD i 0

/-- Product of homogeneous bivariate polynomials. -/
def mul (a b : List ℤ) : List ℤ :=
  if a.isEmpty || b.isEmpty then [] else
  (List.range (a.length + b.length - 1)).map fun k => ((List.range (k + 1)).map fun i => co a i * co b (k - i)).sum

/-- `p^e`. -/
def pw (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | e + 1 => mul (pw p e) p

/-- The complete symmetric polynomial `h_m` (`h_{−1} = 0` is passed as `none`). -/
def hc : Option ℕ → List ℤ
  | none => []
  | some m => List.replicate (m + 1) 1

/-- `h_{j−1}` for `q_* ζ^j`. -/
def qz (j : ℕ) : List ℤ := if j = 0 then [] else hc (some (j - 1))

/-- `c_{d+1}(Sym^d S*) = Π (i x₁ + (d − i) x₂)`. -/
def top (d : ℕ) : List ℤ := (List.range (d + 1)).foldl (fun acc i => mul acc [((d : ℤ) - i), (i : ℤ)]) [1]

/-- `2 ∫_F f`. -/
def intF2 (d : ℕ) (f : List ℤ) : ℤ := -co (mul (mul f (top d)) [1, -2, 1]) 5

/-- `A_c = Σ_{a+b=3−c} C(6,a) (−d)^b`. -/
def A (d c : ℕ) : ℤ := ((List.range (4 - c)).map fun a => (Nat.choose 6 a : ℤ) * (-(d : ℤ)) ^ (3 - c - a)).sum

/-- `K_t = Σ_{c ≥ t} C(c,t) (−2)^{c−t} A_c`. -/
def K (d t : ℕ) : ℤ :=
  ((List.range 4).map fun c => if t ≤ c then (Nat.choose c t : ℤ) * (-2) ^ (c - t) * A d c else 0).sum

/-- `2T`, the doubled Lefschetz trace. -/
def T2 (d : ℕ) : ℤ :=
  ((List.range 3).map fun t => K d t * intF2 d (mul (pw [1, 1] (t + (5 - d))) (qz (3 - t)))).sum

/-- `2 d · tr_h`. -/
def S2 (d : ℕ) : ℤ :=
  ((List.range 5).map fun k => intF2 d (mul (pw [1, 1] (5 - d)) (mul (qz k) (qz (4 - k))))).sum

/-- `b₄` of the vanishing cohomology: Σ_q [t^{(q+1)d − 6}] (1 + t + … + t^{d−2})⁶. -/
def bvan (d : ℕ) : ℤ :=
  ((List.range 5).map fun q => if (q + 1) * d < 6 then 0 else
    co (pw (List.replicate (d - 1) 1) 6) ((q + 1) * d - 6)).sum

/-- **The cylinder scalar, computed in the kernel**: `λ = −d!` for `d = 3, 4, 5`. -/
theorem cylinder_scalar :
    (3 * T2 3 - S2 3 = -(Nat.factorial 3 : ℤ) * 3 * 2 * bvan 3 ∧ bvan 3 = 22) ∧
    (4 * T2 4 - S2 4 = -(Nat.factorial 4 : ℤ) * 4 * 2 * bvan 4 ∧ bvan 4 = 183) ∧
    (5 * T2 5 - S2 5 = -(Nat.factorial 5 : ℤ) * 5 * 2 * bvan 5 ∧ bvan 5 = 820) := by
  decide +kernel

end GaiMua.Research.StandardConjectures.CylinderScalar
