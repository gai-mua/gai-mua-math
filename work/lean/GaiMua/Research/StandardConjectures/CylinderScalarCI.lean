import GaiMua.Research.StandardConjectures.ShimuraNogo

/-!
# The cylinder scalar of Fano complete-intersection fourfolds: `λ = −Π dᵢ!` (M5, P4.8; computed in the kernel)

For a smooth complete-intersection fourfold `Y ⊂ ℙⁿ` (`n = 4 + r`) of multidegree `(d₁, …, d_r)`, `dᵢ ≥ 2`, the Fano scheme
of lines is the zero locus of `⊕ Sym^{dᵢ} S*` in `G(2, n + 1)`, of dimension `2(n − 1) − Σ (dᵢ + 1)`; it is `≥ 2` exactly
when `Σ dᵢ ≤ r + 4`, i.e. when `Y` is Fano. The engine's law (P4.8): the correspondence `α^t ∘ g^{dim F − 2} ∘ α` acts on
`H⁴_van(Y)` by `λ = −Π dᵢ!`. As in `CylinderScalar` (hypersurfaces), `λ · b_van = T − tr_h` with the Lefschetz trace
`T = ∫_I c₃(p^*T_Y − T_q) g^e` and `tr_h = (1/Π dᵢ) Σ_k ∫_F g^e q_*ζ^k q_*ζ^{4−k}`, all Schubert integrals on
`G(2, n + 1)`, and `b_van = χ(Y) − 5`, `χ(Y) = (Π dᵢ) [H⁴] (1 + H)^{n+1} / Π (1 + dᵢ H)`.

* `fano_ci_scalar` — **for all eleven families of smooth Fano complete-intersection fourfolds
  (`2, 3, 4, 5, (2,2), (2,3), (2,4), (3,3), (2,2,2), (2,2,3), (2,2,2,2)`), `λ = −Π dᵢ! ≠ 0`**, computed by the kernel.
-/

namespace GaiMua.Research.StandardConjectures.CylinderScalarCI

open GaiMua.Research.StandardConjectures.CylinderScalar

/-- `c_{d+1}(Sym^d S*)`. -/
def topOne (d : ℕ) : List ℤ := (List.range (d + 1)).foldl (fun acc i => mul acc [((d : ℤ) - i), (i : ℤ)]) [1]

/-- `Π_i c_{dᵢ+1}(Sym^{dᵢ} S*)`. -/
def topAll (ds : List ℕ) : List ℤ := ds.foldl (fun acc d => mul acc (topOne d)) [1]

/-- `n = 4 + r`. -/
def amb (ds : List ℕ) : ℕ := 4 + ds.length

/-- `e = dim F − 2 = 2(n − 1) − Σ (dᵢ + 1) − 2`. -/
def ee (ds : List ℕ) : ℕ := 2 * (amb ds - 1) - (ds.map (· + 1)).sum - 2

/-- `2 ∫_F f` on `G(2, n + 1)`. -/
def intF2 (ds : List ℕ) (f : List ℤ) : ℤ := -co (mul (mul f (topAll ds)) [1, -2, 1]) (amb ds)

/-- Truncated power series in one variable (coefficients up to degree 4): `1 / (1 + d t)`. -/
def geo (d : ℕ) : List ℤ := (List.range 5).map fun k => (-(d : ℤ)) ^ k

/-- Truncated product of series. -/
def smul5 (a b : List ℤ) : List ℤ := (List.range 5).map fun k => ((List.range (k + 1)).map fun i => co a i * co b (k - i)).sum

/-- `(1 + t)^{n+1} / Π (1 + dᵢ t)`, coefficients up to `t⁴`. -/
def ser (ds : List ℕ) : List ℤ :=
  ds.foldl (fun acc d => smul5 acc (geo d)) ((List.range 5).map fun k => (Nat.choose (amb ds + 1) k : ℤ))

/-- `K_t = Σ_{c ≥ t} C(c,t) (−2)^{c−t} b_{3−c}`. -/
def Kc (ds : List ℕ) (t : ℕ) : ℤ :=
  ((List.range 4).map fun c => if t ≤ c then (Nat.choose c t : ℤ) * (-2) ^ (c - t) * co (ser ds) (3 - c) else 0).sum

/-- `2T`. -/
def T2 (ds : List ℕ) : ℤ :=
  ((List.range 3).map fun t => Kc ds t * intF2 ds (mul (pw [1, 1] (t + ee ds)) (qz (3 - t)))).sum

/-- `2 (Π dᵢ) tr_h`. -/
def S2 (ds : List ℕ) : ℤ :=
  ((List.range 5).map fun k => intF2 ds (mul (pw [1, 1] (ee ds)) (mul (qz k) (qz (4 - k))))).sum

/-- `Π dᵢ`. -/
def dg (ds : List ℕ) : ℤ := (ds.map fun d => (d : ℤ)).prod

/-- `Π dᵢ!`. -/
def fact (ds : List ℕ) : ℤ := (ds.map fun d => (Nat.factorial d : ℤ)).prod

/-- `b_van = χ(Y) − 5`. -/
def bvan (ds : List ℕ) : ℤ := dg ds * co (ser ds) 4 - 5

/-- The identity `λ = −Π dᵢ!`: `(Π dᵢ)·2T − 2(Π dᵢ) tr_h = −(Π dᵢ!) (Π dᵢ) 2 b_van`, and `b_van ≠ 0`. -/
def holds (ds : List ℕ) : Bool :=
  dg ds * T2 ds - S2 ds == -(fact ds) * dg ds * 2 * bvan ds && bvan ds != 0

/-- **The eleven Fano complete-intersection fourfolds.** -/
def fanoCI : List (List ℕ) :=
  [[2], [3], [4], [5], [2, 2], [2, 3], [2, 4], [3, 3], [2, 2, 2], [2, 2, 3], [2, 2, 2, 2]]

/-- **`λ = −Π dᵢ!` for every family, computed by the kernel.** -/
theorem fano_ci_scalar : fanoCI.all holds = true := by decide +kernel

/-- The values of `b_van` (a check against the classical Betti numbers). -/
theorem bvan_values : fanoCI.map bvan = [1, 22, 183, 820, 7, 85, 547, 364, 43, 319, 219] := by decide +kernel

end GaiMua.Research.StandardConjectures.CylinderScalarCI
