module

public import GaiMua.Core.Discover.Corr
public import GaiMua.Req

/-!
# Graded sparse worlds: the kernel at high dimension, and B in degree `i` (M5-K, K3/K4; D54)

`GaiMua.Discover.KWorld` stores the cohomology ring as dense lists, so a check costs the fourth power of the dimension
`n` and a world such as `(C₁)⁴` (`n = 256`) is out of reach. This module is the same judgment over a sparse world:

* `GWorld` — the structure constants as sparse rows in arrays (constant-time access), classes on `X × X` as sparse
  triples, operators as dense arrays;
* constructions computed by ring R1: `proj`, `curve`, `product`, `abelian g` for every `g` (the exterior algebra on
  `2g` generators, basis by bit masks), and worlds given by their data;
* **B in degree `i`**, the form of Charles–Markman (Conj. 2.1; `GaiMua.Research.StandardConjectures.LWorld.Bdeg`):
  only the columns of `H^{2d−i}` enter. `checkBlockLambda` checks that the target `T` maps `H^{2d−i}` into `Hⁱ` and
  inverts `L^{d−i}` there; `checkBdeg` checks that a ℚ-combination of the correspondences of the terms agrees with `T`
  on those columns (`bdeg_sound`). On these columns the inverse is unique, so a combination that realizes B in degree
  `i` must agree with `T` there; a dual vector on the block (`checkBdegGap`, `bdeg_gap_sound`) excludes every
  combination of the language.
* ring R2 proposes the coefficients and the dual vectors; ring R1 only checks them (sparse products and one dot
  product per term), with the soundness of `GaiMua.Attack.span_sound`.

The theory the term language rests on is, as for `KWorld`, the hypothesis `AlgG` (closure of algebraic classes under
pullback, sum, product, action and composition; Fulton, Ch. 16).
-/

@[expose] public section

namespace GaiMua.Discover.GW

open GaiMua.LinAlg GaiMua.Discover

/-- A sparse vector: (index, coefficient), possibly with repeated indices (they add). -/
abbrev SV := List (Nat × Rat)
/-- A class on `X × X`: (row, column, coefficient). -/
abbrev SM := List (Nat × Nat × Rat)
/-- An operator on `H`, dense: row `j`, column `k` is the coefficient of `eⱼ` in the image of `e_k`. -/
abbrev DM := Array (Array Rat)

def accum (m : Nat) (es : SV) : Array Rat := es.foldl (fun a e => a.modify e.1 (· + e.2)) (Array.replicate m 0)

def nz (a : Array Rat) : SV := (List.range a.size).filterMap fun i => let x := a.getD i 0; if x == 0 then none else some (i, x)

/-- A graded sparse world. -/
structure GWorld where
  n : Nat
  deg : Array Nat
  mult : Array (Array SV)
  unit : Nat
  top : Nat
  classes : Array SV
  diag : SM
  fdiags : Array SM
  deriving Repr

namespace GWorld

variable (w : GWorld)

def degOf (i : Nat) : Nat := w.deg.getD i 0
def prod (i j : Nat) : SV := (w.mult.getD i #[]).getD j []
def pairing (k i : Nat) : Rat := (w.prod k i).foldl (fun s p => if p.1 == w.top then s + p.2 else s) 0

def normM (es : SV) : SM := (nz (accum (w.n * w.n) es)).map fun (key, x) => (key / w.n, key % w.n, x)
def keyed (γ : SM) : SV := γ.map fun (i, j, x) => (i * w.n + j, x)
def madd (γ δ : SM) : SM := w.normM (w.keyed γ ++ w.keyed δ)
def tensor (a b : SV) : SM := w.normM (a.flatMap fun (i, x) => b.map fun (j, y) => (i * w.n + j, x * y))

/-- The cup product on `X × X`, with the Koszul sign. -/
def cup2 (γ δ : SM) : SM :=
  w.normM (γ.flatMap fun (i, j, x) => δ.flatMap fun (i', j', y) =>
    let s := ksign (w.degOf j) (w.degOf i') * x * y
    (w.prod i i').flatMap fun (k, a) => (w.prod j j').map fun (l, b) => (k * w.n + l, s * a * b))

/-- For each `i`, the `k` with `∫ e_k ∪ eᵢ ≠ 0`. -/
def pcol : Array SV := (Array.range w.n).map fun i =>
  (List.range w.n).filterMap fun k => let p := w.pairing k i; if p == 0 then none else some (k, p)

def zeroM : DM := Array.replicate w.n (Array.replicate w.n 0)
def ident : DM := (Array.range w.n).map fun j => (Array.range w.n).map fun k => if j == k then 1 else 0

/-- The action of a class on `X × X`: `e_k ↦ Σᵢⱼ γᵢⱼ (∫ e_k ∪ eᵢ) eⱼ`. -/
def act (γ : SM) : DM :=
  let pc := w.pcol
  γ.foldl (fun M (i, j, x) => (pc.getD i []).foldl (fun M (k, p) => M.modify j (·.modify k (· + x * p))) M) w.zeroM

def ent (A : DM) (i j : Nat) : Rat := (A.getD i #[]).getD j 0

def mmul (A B : DM) : DM :=
  (Array.range w.n).map fun i => (Array.range w.n).map fun k =>
    (List.range w.n).foldl (fun s j => s + ent A i j * ent B j k) 0

def mulVecD (A : DM) (v : Array Rat) : Array Rat :=
  (Array.range w.n).map fun j => (List.range w.n).foldl (fun s k => s + ent A j k * v.getD k 0) 0

def basisV (e : Nat) : Array Rat := (Array.range w.n).map fun k => if k == e then 1 else 0

def mpow (w : GWorld) (A : DM) : Nat → DM
  | 0 => w.ident
  | m + 1 => w.mmul A (mpow w A m)

def evalK (w : GWorld) : KTerm → SM
  | .diag => w.diag
  | .fdiag s => w.fdiags.getD s []
  | .pull₁ a => w.tensor (w.classes.getD a []) [(w.unit, 1)]
  | .pull₂ a => w.tensor [(w.unit, 1)] (w.classes.getD a [])
  | .add s t => w.madd (evalK w s) (evalK w t)
  | .cup s t => w.cup2 (evalK w s) (evalK w t)

def evalC (w : GWorld) : CTerm → DM
  | .act k => w.act (evalK w k)
  | .comp u v => w.mmul (evalC w u) (evalC w v)

/-- The world is well formed, the unit is a unit, and the diagonal acts as the identity. -/
def checkWorld : Bool :=
  0 < w.n && w.deg.size == w.n && w.top < w.n && w.unit < w.n && w.mult.size == w.n &&
    w.mult.all (·.size == w.n) &&
    (List.range w.n).all (fun i => nz (accum w.n (w.prod w.unit i)) == [(i, 1)]) && w.act w.diag == w.ident

/-- The basis indices of degree `k`. -/
def cols (k : Nat) : List Nat := (List.range w.n).filter (w.degOf · == k)

/-- The columns of an operator at the basis vectors `cs`, flattened. -/
def blk (A : DM) (cs : List Nat) : Vec := cs.flatMap fun k => (List.range w.n).map fun j => ent A j k

/-- On `H^{2d−i}` the target maps into `Hⁱ` and inverts `L^{d−i}`; on `Hⁱ`, `T ∘ L^{d−i}` is the identity. -/
def checkBlockLambda (L T : DM) (d i : Nat) : Bool :=
  i < d && w.degOf w.top == 2 * d &&
    let P := w.mpow L (d - i)
    (w.cols (2 * d - i)).all (fun e =>
      let te := w.mulVecD T (w.basisV e)
      w.mulVecD P te == w.basisV e && (List.range w.n).all fun j => te.getD j 0 == 0 || w.degOf j == i) &&
    (w.cols i).all fun e => w.mulVecD T (w.mulVecD P (w.basisV e)) == w.basisV e

/-- **B in degree `i`, checked on the block.** -/
def checkBdeg (L : CTerm) (T : DM) (d i : Nat) (terms : List CTerm) (c : Vec) : Bool :=
  w.checkWorld && w.checkBlockLambda (w.evalC L) T d i && c.length == terms.length &&
    let cs := w.cols (2 * d - i)
    combo (terms.map fun t => w.blk (w.evalC t) cs) c (cs.length * w.n) == w.blk T cs

/-- **A gap on the block**: a dual vector orthogonal to the block of every term and not to that of the target. -/
def checkBdegGap (L : CTerm) (T : DM) (d i : Nat) (terms : List CTerm) (dual : Vec) : Bool :=
  w.checkWorld && w.checkBlockLambda (w.evalC L) T d i &&
    let cs := w.cols (2 * d - i)
    Attack.checkSpan (terms.map fun t => w.blk (w.evalC t) cs) (cs.length * w.n) (w.blk T cs) dual

end GWorld

/-- The theory of algebraic cycles the term language rests on, for a graded sparse world. -/
structure AlgG (w : GWorld) where
  algK : SM → Prop
  algC : DM → Prop
  diag : algK w.diag
  fdiag : ∀ s, algK (w.evalK (.fdiag s))
  pull₁ : ∀ a, algK (w.evalK (.pull₁ a))
  pull₂ : ∀ a, algK (w.evalK (.pull₂ a))
  add : ∀ γ δ, algK γ → algK δ → algK (w.madd γ δ)
  cup : ∀ γ δ, algK γ → algK δ → algK (w.cup2 γ δ)
  act : ∀ γ, algK γ → algC (w.act γ)
  comp : ∀ A B, algC A → algC B → algC (w.mmul A B)

theorem classG_algebraic {w : GWorld} (A : AlgG w) : ∀ k : KTerm, A.algK (w.evalK k)
  | .diag => A.diag
  | .fdiag s => A.fdiag s
  | .pull₁ a => A.pull₁ a
  | .pull₂ a => A.pull₂ a
  | .add s t => A.add _ _ (classG_algebraic A s) (classG_algebraic A t)
  | .cup s t => A.cup _ _ (classG_algebraic A s) (classG_algebraic A t)

theorem termG_algebraic {w : GWorld} (A : AlgG w) : ∀ c : CTerm, A.algC (w.evalC c)
  | .act k => A.act _ (classG_algebraic A k)
  | .comp u v => A.comp _ _ (termG_algebraic A u) (termG_algebraic A v)

/-- **Soundness of B in degree `i`.** Every term is algebraic, a ℚ-combination of them agrees with the target on
`H^{2d−i}`, and there the target maps into `Hⁱ` and inverts `L^{d−i}`. -/
@[gaimua_req "GM-TGD-005"]
theorem bdeg_sound (w : GWorld) (A : AlgG w) (L : CTerm) (T : DM) (d i : Nat) (terms : List CTerm) (c : Vec)
    (h : w.checkBdeg L T d i terms c = true) :
    (∀ t ∈ terms, A.algC (w.evalC t)) ∧
      combo (terms.map fun t => w.blk (w.evalC t) (w.cols (2 * d - i))) c ((w.cols (2 * d - i)).length * w.n) =
        w.blk T (w.cols (2 * d - i)) ∧ w.checkBlockLambda (w.evalC L) T d i = true := by
  simp only [GWorld.checkBdeg, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨fun t _ => termG_algebraic A t, h.2, h.1.1.2⟩

/-- **Soundness of a gap on the block.** No combination of the terms agrees with the target on `H^{2d−i}`. -/
@[gaimua_req "GM-TGD-005"]
theorem bdeg_gap_sound (w : GWorld) (L : CTerm) (T : DM) (d i : Nat) (terms : List CTerm) (dual : Vec)
    (h : w.checkBdegGap L T d i terms dual = true) :
    ∀ c : Vec, c.length = terms.length →
      combo (terms.map fun t => w.blk (w.evalC t) (w.cols (2 * d - i))) c ((w.cols (2 * d - i)).length * w.n) ≠
        w.blk T (w.cols (2 * d - i)) := by
  simp only [GWorld.checkBdegGap, Bool.and_eq_true] at h
  intro c hc
  exact Attack.span_sound _ _ _ _ h.2 c (by simpa using hc)

/-! ## The constructions, computed by ring R1 -/

/-- `Pᵈ`. -/
def proj (d : Nat) : GWorld where
  n := d + 1
  deg := (Array.range (d + 1)).map (2 * ·)
  mult := (Array.range (d + 1)).map fun a => (Array.range (d + 1)).map fun b => if a + b ≤ d then [(a + b, 1)] else []
  unit := 0
  top := d
  classes := if d == 0 then #[[(0, 1)]] else #[[(0, 1)], [(1, 1)]]
  diag := (List.range (d + 1)).map fun a => (a, d - a, 1)
  fdiags := #[]

/-- A curve of genus `g`: `1`, `a₁ … a_g`, `b₁ … b_g`, the point; `aᵢ ∪ bᵢ = pt = −bᵢ ∪ aᵢ`. -/
def curve (g : Nat) : GWorld where
  n := 2 * g + 2
  deg := (Array.range (2 * g + 2)).map fun i => if i == 0 then 0 else if i == 2 * g + 1 then 2 else 1
  mult := (Array.range (2 * g + 2)).map fun i => (Array.range (2 * g + 2)).map fun j =>
    if i == 0 then [(j, 1)] else if j == 0 then [(i, 1)]
    else if 1 ≤ i && i ≤ g && j == i + g then [(2 * g + 1, 1)]
    else if g + 1 ≤ i && i ≤ 2 * g && i == j + g then [(2 * g + 1, -1)] else []
  unit := 0
  top := 2 * g + 1
  classes := #[[(0, 1)], [(2 * g + 1, 1)]]
  diag := [(0, 2 * g + 1, 1), (2 * g + 1, 0, 1)] ++
    (List.range g).flatMap fun i => [(i + 1, i + 1 + g, -1), (i + 1 + g, i + 1, 1)]
  fdiags := #[]

/-- `X × Y`: basis `eᵢ ⊗ fⱼ` at index `i · n_Y + j`, products with the Koszul sign. -/
def product (X Y : GWorld) : GWorld :=
  let ny := Y.n
  let n := X.n * ny
  let ix (i j : Nat) := i * ny + j
  let pullX (g : SM) : SM := g.map fun (i, k, v) => (ix i Y.unit, ix k Y.unit, v)
  let pullY (g : SM) : SM := g.map fun (j, l, v) => (ix X.unit j, ix X.unit l, v)
  { n
    deg := (Array.range n).map fun a => X.degOf (a / ny) + Y.degOf (a % ny)
    mult := (Array.range n).map fun a => (Array.range n).map fun b =>
      let i := a / ny; let j := a % ny; let k := b / ny; let l := b % ny
      let s := ksign (Y.degOf j) (X.degOf k)
      (X.prod i k).flatMap fun (p, x) => (Y.prod j l).map fun (q, y) => (ix p q, s * x * y)
    unit := ix X.unit Y.unit
    top := ix X.top Y.top
    classes := X.classes.map (fun c => c.map fun (i, x) => (ix i Y.unit, x)) ++
      Y.classes.map (fun c => c.map fun (j, y) => (ix X.unit j, y))
    diag := X.diag.flatMap fun (i, k, vx) => Y.diag.map fun (j, l, vy) =>
      (ix i j, ix k l, ksign (X.degOf k) (Y.degOf j) * vx * vy)
    fdiags := #[pullX X.diag, pullY Y.diag] ++ X.fdiags.map pullX ++ Y.fdiags.map pullY }

def popcount (m : Nat) : Nat := (List.range 64).foldl (fun s b => if m.testBit b then s + 1 else s) 0

/-- The sign of `e_s ∧ e_t` for bit masks `s`, `t` with no common bit: `(−1)^{#{(x, y) : x ∈ s, y ∈ t, y < x}}`. -/
def wsign (m s t : Nat) : Rat :=
  let inv := (List.range m).foldl (fun c x => if s.testBit x then
    c + (List.range x).foldl (fun c' y => if t.testBit y then c' + 1 else c') 0 else c) 0
  if inv % 2 == 1 then -1 else 1

/-- A simple abelian variety of dimension `g`: `Λ• ℚ^{2g}`, basis by bit masks, `θ = Σ eᵢ ∧ e_{g+i}` and its
powers declared algebraic, the diagonal by Poincaré duality. -/
def abelian (g : Nat) : GWorld :=
  let m := 2 * g
  let n := 2 ^ m
  let top := n - 1
  let mul (s t : Nat) : SV := if s &&& t == 0 then [(s ||| t, wsign m s t)] else []
  let w0 : GWorld := { n, deg := (Array.range n).map popcount, mult := (Array.range n).map fun s =>
      (Array.range n).map fun t => mul s t, unit := 0, top, classes := #[], diag := [], fdiags := #[] }
  let theta : SV := (List.range g).map fun i => ((2 ^ i) ||| (2 ^ (g + i)), 1)
  let cupV (u v : SV) : SV := nz (accum n (u.flatMap fun (i, x) => v.flatMap fun (j, y) =>
    (w0.prod i j).map fun (k, z) => (k, x * y * z)))
  let powers := (List.range g).foldl (fun acc _ => acc ++ [cupV acc.getLast! theta]) [[(0, 1)]]
  let diag : SM := (List.range n).map fun j =>
    let c := top ^^^ j
    (c, j, 1 / (wsign m j c))
  { w0 with classes := powers.toArray, diag }

/-- The pullback of a class `c` of an abelian world along `μ : A × A → A` (`σ = 1` for the group law, `−1` for the
difference): `μ*` is a ring map with `μ*(eᵢ) = eᵢ ⊗ 1 + σ · 1 ⊗ eᵢ` on the generators (bit `i`), so `μ*(e_s)` is the
cup product of these over the bits of `s` in increasing order. -/
def GWorld.pullAlong (w : GWorld) (σ : Rat) (c : SV) : SM :=
  w.normM (c.flatMap fun (s, x) =>
    let img := (List.range 64).foldl (fun img b =>
      if s.testBit b then w.cup2 img [(2 ^ b, 0, 1), (0, 2 ^ b, σ)] else img) [(0, 0, 1)]
    w.keyed (img.map fun (i, j, v) => (i, j, x * v)))

/-- An abelian world extended by the pullback of one of its declared classes along the group law or the difference:
the construction the forge forms on a certified language gap (GMLS; `GaiMua.Discover.Construction.pull`). -/
def GWorld.extendPull (w : GWorld) (σ : Rat) (k : Nat) : GWorld :=
  { w with fdiags := w.fdiags.push (w.pullAlong σ (w.classes.getD k [])) }

/- Controls (that small worlds are admitted and a wrong diagonal refused) run against the kernel service in the
engine's tests: the array operations do not reduce in the kernel's `decide`. -/

end GaiMua.Discover.GW
