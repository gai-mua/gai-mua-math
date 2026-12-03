import GaiMua.Research.StandardConjectures.CylinderScalarCI

/-!
# The cylinder scalar of Gushel–Mukai fourfolds: `λ = −6` (M5, P4.9; Atiyah–Bott localization in the kernel)

`Y = G(2,5) ∩ H ∩ Q ⊂ ℙ⁹` (Plücker). Lines of `G(2,5)` are flags `V₁ ⊂ V₃` (`M = Fl(1,3;5)`, dimension 8), the line being
`{V₂ : V₁ ⊂ V₂ ⊂ V₃} = ℙ(V₃/V₁)`; the Fano scheme of lines `F ⊂ M` is the zero locus of
`(V₁* ⊗ (V₃/V₁)*) ⊕ (V₁*² ⊗ Sym²(V₃/V₁)*)` (dimension 3), polarized by `g = c₁((V₁ ⊗ V₃/V₁)*)`. As for hypersurfaces,
`λ · b_van = T − tr_amb` with `T = ∫_{I_F} c₃(p^*T_Y − T_q) g` and `tr_amb` the trace of `α^t g α` on the image of
`H^*(G(2,5))`. Every integral is an Atiyah–Bott sum over the torus-fixed points (60 on `ℙ(V₃/V₁)` over `M`, 10 on
`G(2,5)`) with the weights `3, 11, 29, 53, 97` (the sum does not depend on them: Atiyah–Bott; the engine re-checked with
`2, 7, 19, 43, 101`).

* `gm_scalar` — **`T = −80`, `tr_amb = 52`, `χ(Y) = 28`**: `b_van = 28 − 6 = 22` (`h^{3,1} = 1`, `h^{2,2}_van = 20`) and
  **`λ = −6`**, computed by the kernel.
-/

namespace GaiMua.Research.StandardConjectures.GMScalar

/-- The torus weights. -/
def wt (a : ℕ) : ℚ := [3, 11, 29, 53, 97].getD a 0

/-- Multiply a truncated series by `1 + a t`. -/
def mulLin (s : List ℚ) (a : ℚ) : List ℚ :=
  (List.range s.length).map fun j => s.getD j 0 + (if j = 0 then 0 else a * s.getD (j - 1) 0)

/-- Divide a truncated series by `1 + b t`. -/
def divLin (s : List ℚ) (b : ℚ) : List ℚ :=
  (List.range s.length).foldl (fun acc j => acc ++ [s.getD j 0 - (if j = 0 then 0 else b * acc.getD (j - 1) 0)]) []

/-- `c_k (⊕ plus − ⊕ minus)`. -/
def cvirt (plus minus : List ℚ) (k : ℕ) : ℚ :=
  (minus.foldl divLin (plus.foldl mulLin ((List.range (k + 1)).map fun j => if j = 0 then 1 else 0))).getD k 0

/-- Product of a list. -/
def pr (l : List ℚ) : ℚ := l.foldl (· * ·) 1

/-- The complement of a list of indices in `0..4`. -/
def compl (xs : List ℕ) : List ℕ := (List.range 5).filter fun b => !xs.contains b

/-- `T_{G(2,5)}` at `V₂ = ⟨e_a, e_b⟩`. -/
def tG (a b : ℕ) : List ℚ := [a, b].flatMap fun x => (compl [a, b]).map fun c => wt c - wt x

/-- Flags `(i, j, k)`, `j < k`, `i ∉ {j, k}`. -/
def flags : List (ℕ × ℕ × ℕ) :=
  (List.range 5).flatMap fun i => ((compl [i]).flatMap fun j => ((compl [i]).filter (j < ·)).map fun k => (i, j, k))

/-- `T_{Fl}` at a flag. -/
def tFl (i j k : ℕ) : List ℚ := [wt j - wt i, wt k - wt i] ++ ([i, j, k].flatMap fun a => (compl [i, j, k]).map fun b => wt b - wt a)

/-- `N_F` at a flag. -/
def nF (i j k : ℕ) : List ℚ :=
  [-(wt i + wt j), -(wt i + wt k), -(2 * wt i + 2 * wt j), -(2 * wt i + wt j + wt k), -(2 * wt i + 2 * wt k)]

/-- `g` at a flag. -/
def gF (i j k : ℕ) : ℚ := -(2 * wt i + wt j + wt k)

/-- The Lefschetz trace `T`. -/
def T : ℚ := (flags.map fun ⟨i, j, k⟩ => ([j, k].map fun m =>
    let o := if m = j then k else j
    let o1 := -(wt i + wt m)
    let tq := wt o - wt m
    cvirt (tG i m) [o1, 2 * o1, tq] 3 * gF i j k * pr (nF i j k) / (pr (tFl i j k) * tq)).sum).sum

/-- `α(f) = q_* p^* f` at a flag by fibre localization (`f` a function of `σ₁, σ₁₁` at `V₂`). -/
def alpha (f : ℚ → ℚ → ℚ) (i j k : ℕ) : ℚ :=
  ([j, k].map fun m => let o := if m = j then k else j; f (-(wt i + wt m)) (wt i * wt m) / (wt o - wt m)).sum

/-- `∫_F g α(a) α(b)`. -/
def corr (fa fb : ℚ → ℚ → ℚ) : ℚ :=
  (flags.map fun ⟨i, j, k⟩ => gF i j k * alpha fa i j k * alpha fb i j k * pr (nF i j k) / pr (tFl i j k)).sum

/-- `∫_Y f` (Y = G ∩ H ∩ Q). -/
def intY (f : ℚ → ℚ → ℚ) : ℚ :=
  ((List.range 5).flatMap fun a => ((List.range 5).filter (a < ·)).map fun b =>
    let s1 := -(wt a + wt b)
    f s1 (wt a * wt b) * s1 * (2 * s1) / pr (tG a b)).sum

/-- Trace on a rank-one ambient piece `⟨u⟩ ⊂ H^{2k}` paired with `⟨v⟩ ⊂ H^{8−2k}`. -/
def tr1 (u v : ℚ → ℚ → ℚ) : ℚ := corr u v / intY fun s t => u s t * v s t

/-- Trace on the rank-two ambient piece of `H⁴` (basis `σ₁², σ₁₁`). -/
def tr2 : ℚ :=
  let a : ℚ → ℚ → ℚ := fun s _ => s * s
  let b : ℚ → ℚ → ℚ := fun _ t => t
  let g11 := intY fun s t => a s t * a s t
  let g12 := intY fun s t => a s t * b s t
  let g22 := intY fun s t => b s t * b s t
  let m11 := corr a a
  let m12 := corr a b
  let m21 := corr b a
  let m22 := corr b b
  -- trace of M G⁻¹ for symmetric G
  (m11 * g22 - m12 * g12 - m21 * g12 + m22 * g11) / (g11 * g22 - g12 * g12)

/-- The trace on the ambient part. -/
def trAmb : ℚ :=
  tr1 (fun _ _ => 1) (fun s _ => s ^ 4) + tr1 (fun s _ => s) (fun s _ => s ^ 3) + tr2 +
    tr1 (fun s _ => s ^ 3) (fun s _ => s) + tr1 (fun s _ => s ^ 4) (fun _ _ => 1)

/-- `χ(Y) = ∫_Y c₄(T_G − O(1) − O(2))`. -/
def chi : ℚ :=
  ((List.range 5).flatMap fun a => ((List.range 5).filter (a < ·)).map fun b =>
    let s1 := -(wt a + wt b)
    cvirt (tG a b) [s1, 2 * s1] 4 * s1 * (2 * s1) / pr (tG a b)).sum

/-- **The GM cylinder scalar, computed in the kernel**: `λ = (T − tr_amb) / (χ − 6) = −6`. -/
theorem gm_scalar : T = -80 ∧ trAmb = 52 ∧ chi = 28 ∧ (T - trAmb) / (chi - 6) = -6 := by decide +kernel

end GaiMua.Research.StandardConjectures.GMScalar
