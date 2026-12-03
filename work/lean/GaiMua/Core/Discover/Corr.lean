module

public import GaiMua.Core.Attack.Certified
public import GaiMua.Req

/-!
# Correspondences as terms: the generation space of a `span` obstruction (M4-3; M4-PLAN §1.3, §1.4)

A certified `span` obstruction (`GaiMua.Attack.span_sound`) says that the target operator is not a ℚ-combination of
the correspondences at hand: a new generator is needed. The generation space it determines is the set of
correspondences built from the world's algebraic data by operations that preserve algebraicity. This module gives
that space as a term language evaluated by ring R1, so a generator the engine proposes is a *term*, and its matrix is
computed here, not supplied. The worlds are terms as well (`WTerm`): projective spaces, curves of genus `g`, and
products, each constructed here.

**The world** (`KWorld`) is the finite shadow of `H*(X, ℚ)` of a smooth projective variety: a graded basis, the
structure constants of the cup product, the unit, the index of the class of a point (so `∫ v` is that coordinate),
the declared algebraic classes of `X`, the Künneth coordinates of the class of the diagonal, and, for a product, the
pullbacks to `X × X` of the diagonals of its factors. A class on `X × X` is a matrix `γ`, the coefficient of
`eᵢ ⊗ eⱼ` at `(i, j)`; products follow the Koszul sign rule `(a ⊗ b) ∪ (c ⊗ d) = (−1)^{|b||c|} (a ∪ c) ⊗ (b ∪ d)`.
A world is admitted only if its unit is a unit and its diagonal acts as the identity (`checkWorld`), which is how a
wrong sign anywhere in a construction is caught.

**The terms** are classes on `X × X` (`KTerm`): the diagonal, the pullbacks of the diagonals of the factors,
`pr₁*α`, `pr₂*α` of declared classes, sums and cup products; and correspondences (`CTerm`): the action
`x ↦ pr₂*(pr₁*x ∪ γ)` of a class, and composites. The exterior product `α × β = pr₁*α ∪ pr₂*β` is not an operation
of the language; it is a term of it.

**What is proved.** That pullback, sum, intersection product, the action of a cycle and the composition of
correspondences preserve algebraicity, and that the diagonals and the declared classes are algebraic (a linear
section of `Pᵈ`, the point of a curve, the pullbacks of these to a product), is theory (Fulton, *Intersection Theory*,
Ch. 16) this module does not prove; it is the hypothesis `Algebraicity`, a structure whose fields are exactly these
closure properties of a predicate. Given it, every term is algebraic (`term_algebraic`), and an accepted `checkB`
shows that the target operator — checked here to be the inverse `Λ` of `L^{d−i}: Hⁱ → H^{2d−i}` for every `i < d`,
zero on `H^{≤d}` (`checkLambda`, `lambda_sound`) — is a ℚ-combination of algebraic correspondences (`b_sound`): the
finite form of Lefschetz's standard conjecture B for the world, relative to `Algebraicity`.
-/

@[expose] public section

namespace GaiMua.Discover

open GaiMua.LinAlg

/-- The finite shadow of the rational cohomology of a smooth projective variety. -/
structure KWorld where
  n : Nat
  deg : List Nat
  mult : List (List Vec)
  unit : Vec
  top : Nat
  classes : List Vec
  diag : Mat
  fdiags : List Mat
  deriving Repr

def sumR (l : List Nat) (f : Nat → Rat) : Rat := l.foldl (fun s i => s + f i) 0
def entry (v : Vec) (i : Nat) : Rat := v.getD i 0
def mentry (A : Mat) (i j : Nat) : Rat := (A.getD i []).getD j 0
def unitVec (n k : Nat) : Vec := (List.range n).map fun j => if j = k then 1 else 0
def mzero (n : Nat) : Mat := List.replicate n (zeros n)
def madd (A B : Mat) : Mat := List.zipWith vadd A B
def outer (u v : Vec) : Mat := u.map fun a => v.map (a * ·)
def vtensor (u v : Vec) : Vec := u.flatMap fun a => v.map (a * ·)
/-- The Koszul sign `(−1)^{ab}`. -/
def ksign (a b : Nat) : Rat := if a * b % 2 == 1 then -1 else 1
/-- The nonzero entries of a matrix. -/
def nonzero (A : Mat) : List (Nat × Nat × Rat) :=
  A.zipIdx.flatMap fun (r, i) => (r.zipIdx.filter (·.1 != 0)).map fun (x, j) => (i, j, x)

namespace KWorld

def idx (w : KWorld) : List Nat := List.range w.n
def basis (w : KWorld) (i : Nat) : Vec := unitVec w.n i
def degOf (w : KWorld) (i : Nat) : Nat := w.deg.getD i 0
def prod (w : KWorld) (i j : Nat) : Vec := (w.mult.getD i []).getD j (zeros w.n)

/-- The cup product on `X`. -/
def cup (w : KWorld) (u v : Vec) : Vec :=
  w.idx.map fun k => sumR w.idx fun i => sumR w.idx fun j => entry u i * entry v j * entry (w.prod i j) k

/-- `∫ eᵢ ∪ eⱼ`. -/
def pairing (w : KWorld) (i j : Nat) : Rat := entry (w.prod i j) w.top

/-- `a ⊗ b` on `X × X`. -/
def tensor (w : KWorld) (a b : Vec) : Mat := w.idx.map fun i => w.idx.map fun j => entry a i * entry b j

/-- The cup product on `X × X` in Künneth coordinates, with the Koszul sign. -/
def cup2 (w : KWorld) (γ δ : Mat) : Mat :=
  (nonzero γ).foldl (fun acc (i, j, x) => (nonzero δ).foldl (fun acc (i', j', y) =>
    madd acc (outer (smul (ksign (w.degOf j) (w.degOf i') * x * y) (w.prod i i')) (w.prod j j'))) acc) (mzero w.n)

/-- The action of a class on `X × X`: `x ↦ pr₂*(pr₁*x ∪ γ) = Σᵢⱼ γᵢⱼ (∫ x ∪ eᵢ) eⱼ`, as a matrix (row `j`, column
`k`). -/
def act (w : KWorld) (γ : Mat) : Mat :=
  w.idx.map fun j => w.idx.map fun k => sumR w.idx fun i => mentry γ i j * w.pairing k i

/-- The composite of two operators. -/
def mmul (w : KWorld) (A B : Mat) : Mat :=
  w.idx.map fun i => w.idx.map fun k => sumR w.idx fun j => mentry A i j * mentry B j k

def mpow (w : KWorld) (A : Mat) : Nat → Mat
  | 0 => w.idx.map w.basis
  | m + 1 => w.mmul A (w.mpow A m)

def ident (w : KWorld) : Mat := w.idx.map w.basis

/-- The world is well formed, the unit is a unit, and the diagonal acts as the identity. -/
def checkWorld (w : KWorld) : Bool :=
  0 < w.n && w.deg.length == w.n && w.top < w.n && w.unit.length == w.n && w.mult.length == w.n &&
    w.mult.all (fun r => r.length == w.n && r.all (·.length == w.n)) && w.classes.all (·.length == w.n) &&
    w.diag.length == w.n && w.diag.all (·.length == w.n) &&
    w.fdiags.all (fun A => A.length == w.n && A.all (·.length == w.n)) &&
    w.idx.all (fun i => w.cup w.unit (w.basis i) == w.basis i) && w.act w.diag == w.ident

/-- `Σₐ cₐ · (eₐ ∪ e_k)`, the product of a vector with a basis vector on the right. -/
def cupRight (w : KWorld) (u : Vec) (k : Nat) : Vec :=
  w.idx.foldl (fun acc a => vadd acc ((w.prod a k).map (entry u a * ·))) (zeros w.n)

/-- `Σ_b c_b · (eᵢ ∪ e_b)`. -/
def cupLeft (w : KWorld) (i : Nat) (u : Vec) : Vec :=
  w.idx.foldl (fun acc b => vadd acc ((w.prod i b).map (entry u b * ·))) (zeros w.n)

/-- A world given by its data (M5, D54) must be an algebra of the kind a cohomology ring is: graded-commutative with
the Koszul sign, homogeneous (a product of classes of degrees `a`, `b` has degree `a + b`), and associative. -/
def checkAlgebra (w : KWorld) : Bool :=
  w.idx.all fun i => w.idx.all fun j =>
    w.prod i j == (w.prod j i).map (ksign (w.degOf i) (w.degOf j) * ·) &&
    (w.idx.all fun k => entry (w.prod i j) k == 0 || w.degOf k == w.degOf i + w.degOf j) &&
    w.idx.all fun k => w.cupRight (w.prod i j) k == w.cupLeft i (w.prod j k)

/-! ### The constructions -/

/-- `Pᵈ`: basis `hᵏ` in degree `2k`; the algebraic classes `1` and `h`; the diagonal `Σ hᵃ ⊗ h^{d−a}`. -/
def proj (d : Nat) : KWorld :=
  let n := d + 1
  { n, deg := (List.range n).map (2 * ·),
    mult := (List.range n).map fun a => (List.range n).map fun b => if a + b ≤ d then unitVec n (a + b) else zeros n,
    unit := unitVec n 0, top := d, classes := if d = 0 then [unitVec n 0] else [unitVec n 0, unitVec n 1],
    diag := (List.range n).map fun a => (List.range n).map fun b => if a + b = d then 1 else 0, fdiags := [] }

/-- A curve of genus `g`: basis `1, a₁, …, a_g, b₁, …, b_g, pt` with `aᵢ ∪ bᵢ = pt = −bᵢ ∪ aᵢ`; the algebraic
classes `1` and `pt`. -/
def curve (g : Nat) : KWorld :=
  let n := 2 * g + 2
  let pt := 2 * g + 1
  let isA (i : Nat) : Bool := 1 ≤ i && i ≤ g
  let isB (i : Nat) : Bool := g + 1 ≤ i && i ≤ 2 * g
  { n, deg := (List.range n).map fun i => if i = 0 then 0 else if i = pt then 2 else 1,
    mult := (List.range n).map fun i => (List.range n).map fun j =>
      if i = 0 then unitVec n j else if j = 0 then unitVec n i
      else if isA i && j == i + g then unitVec n pt
      else if isB i && i == j + g then smul (-1) (unitVec n pt) else zeros n,
    unit := unitVec n 0, top := pt, classes := [unitVec n 0, unitVec n pt],
    diag := (List.range n).map fun i => (List.range n).map fun j =>
      if (i = 0 && j = pt) || (i = pt && j = 0) then 1
      else if isA i && j == i + g then -1 else if isB i && i == j + g then 1 else 0,
    fdiags := [] }

/-- `X × Y`, the basis `eᵢ ⊗ fⱼ` at `i·n_Y + j`. -/
def product (X Y : KWorld) : KWorld :=
  let n := X.n * Y.n
  let ix := List.range n
  let fst (a : Nat) := a / Y.n
  let snd (a : Nat) := a % Y.n
  let pullX (Γ : Mat) : Mat := ix.map fun a => ix.map fun b =>
    mentry Γ (fst a) (fst b) * entry Y.unit (snd a) * entry Y.unit (snd b)
  let pullY (Γ : Mat) : Mat := ix.map fun a => ix.map fun b =>
    entry X.unit (fst a) * entry X.unit (fst b) * mentry Γ (snd a) (snd b)
  { n, deg := ix.map fun a => X.degOf (fst a) + Y.degOf (snd a),
    mult := ix.map fun a => ix.map fun b =>
      smul (ksign (Y.degOf (snd a)) (X.degOf (fst b))) (vtensor (X.prod (fst a) (fst b)) (Y.prod (snd a) (snd b))),
    unit := vtensor X.unit Y.unit, top := X.top * Y.n + Y.top,
    classes := X.classes.map (vtensor · Y.unit) ++ Y.classes.map (vtensor X.unit ·),
    diag := ix.map fun a => ix.map fun b =>
      ksign (X.degOf (fst b)) (Y.degOf (snd a)) * mentry X.diag (fst a) (fst b) * mentry Y.diag (snd a) (snd b),
    fdiags := [pullX X.diag, pullY Y.diag] ++ X.fdiags.map pullX ++ Y.fdiags.map pullY }

/-! ### Abelian varieties: the exterior algebra on `H¹`, and pullbacks along the group law -/

/-- The subsets of size `k` of a list, in lexicographic order. -/
def combos : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: l => (combos k l).map (a :: ·) ++ combos (k + 1) l

/-- The basis of `Λ* ℚ^m`: the increasing lists, by size. -/
def extBasis (m : Nat) : List (List Nat) := (List.range (m + 1)).flatMap fun k => combos k (List.range m)

/-- The sign of `e_s ∧ e_t` against `e_{s ∪ t}` (the parity of the inversions), `0` when they meet. -/
def wedgeSign (s t : List Nat) : Rat :=
  if s.any t.contains then 0
  else if ((s.map fun x => (t.filter (· < x)).length).sum) % 2 == 1 then -1 else 1

/-- The union of two subsets of `{0, …, m−1}`, increasing. -/
def merge (m : Nat) (s t : List Nat) : List Nat := (List.range m).filter fun x => s.contains x || t.contains x

/-- An abelian variety of dimension `g`: `H* = Λ* H¹`, `H¹` with basis `a₁ … a_g, b₁ … b_g`; the declared classes are
the powers of the polarization `θ = Σ aᵢ bᵢ` (the Néron–Severi group of a simple abelian variety with its principal
polarization); the class of the point is the top class. -/
def abelian (g : Nat) : KWorld :=
  let m := 2 * g
  let B := extBasis m
  let n := B.length
  let ix := fun (s : List Nat) => B.idxOf s
  let mult := B.map fun s => B.map fun t =>
    let c := wedgeSign s t
    if c == 0 then zeros n else smul c (unitVec n (ix (merge m s t)))
  let base : KWorld := KWorld.mk n (B.map List.length) mult (unitVec n 0) (n - 1) [] [] []
  let theta : Vec := (List.range n).map fun k => if (List.range g).any (fun i => B.getD k [] == [i, g + i]) then 1 else 0
  let powers := (List.range (g + 1)).foldl (fun acc _ => acc ++ [base.cup (acc.getLast?.getD (unitVec n 0)) theta])
    [unitVec n 0]
  let compl := fun (s : List Nat) => (List.range m).filter (!s.contains ·)
  let diag : Mat := B.map fun s => B.map fun t => if s == compl t then (base.pairing (ix t) (ix s))⁻¹ else 0
  KWorld.mk n base.deg mult base.unit base.top (powers.take (g + 1)) diag []

/-- The morphisms `A × A → A` along which a class is pulled back: the group law and the difference. -/
inductive Morph where
  | add
  | sub
  deriving DecidableEq, Repr

/-- `μ*(e_k)` for a basis vector of `H¹`: `e_k ⊗ 1 + 1 ⊗ e_k` (or `−` for the difference). -/
def pullH1 (w : KWorld) (μ : Morph) (k : Nat) : Mat :=
  madd (w.tensor (w.basis k) w.unit) (w.tensor w.unit (smul (if μ == .add then 1 else -1) (w.basis k)))

/-- `μ*` of a declared class: `μ*` is a ring map, so `μ*(e_{s₁} ∧ … ∧ e_{s_r}) = μ*(e_{s₁}) ∪ … ∪ μ*(e_{s_r})`. -/
def pullAlong (w : KWorld) (g : Nat) (μ : Morph) (c : Vec) : Mat :=
  let B := extBasis (2 * g)
  (B.zipIdx.filter fun (_, i) => entry c i != 0).foldl (fun acc (s, i) =>
    let one : Mat := w.tensor w.unit w.unit
    let img := s.foldl (fun m k => w.cup2 m (pullH1 w μ (B.idxOf [k]))) one
    madd acc (img.map (smul (entry c i)))) (mzero w.n)

end KWorld

/-- A world extension: the pullback of declared class `k` along a morphism `A × A → A`, as a new class on `X × X`. -/
inductive Construction where
  | pull (μ : KWorld.Morph) (k : Nat)
  deriving DecidableEq, Repr

/-- Worlds as terms. -/
inductive WTerm where
  | proj (d : Nat)
  | curve (g : Nat)
  | prod (x y : WTerm)
  | abelian (g : Nat)
  | extend (x : WTerm) (c : Construction)
  deriving DecidableEq, Repr

/-- The dimension of the abelian variety a world term is built on, if it is one. -/
def WTerm.genus? : WTerm → Option Nat
  | .abelian g => some g
  | .extend x _ => x.genus?
  | _ => none

/-- The world of a term. An extension is admitted only on a world with a group law; elsewhere its world has no
diagonal and `checkWorld` refuses it. -/
def WTerm.eval : WTerm → KWorld
  | .proj d => KWorld.proj d
  | .curve g => KWorld.curve g
  | .prod x y => KWorld.product x.eval y.eval
  | .abelian g => KWorld.abelian g
  | .extend x (.pull μ k) =>
    let w := x.eval
    match x.genus? with
    | some g => { w with fdiags := w.fdiags ++ [KWorld.pullAlong w g μ (w.classes.getD k [])] }
    | none => { w with diag := [] }

/-- Classes on `X × X`. -/
inductive KTerm where
  | diag
  | fdiag (s : Nat)
  | pull₁ (a : Nat)
  | pull₂ (a : Nat)
  | add (s t : KTerm)
  | cup (s t : KTerm)
  deriving DecidableEq, Repr

/-- Correspondences of `X`. -/
inductive CTerm where
  | act (k : KTerm)
  | comp (u v : CTerm)
  deriving DecidableEq, Repr

def evalK (w : KWorld) : KTerm → Mat
  | .diag => w.diag
  | .fdiag s => w.fdiags.getD s (mzero w.n)
  | .pull₁ a => w.tensor (w.classes.getD a []) w.unit
  | .pull₂ a => w.tensor w.unit (w.classes.getD a [])
  | .add s t => madd (evalK w s) (evalK w t)
  | .cup s t => w.cup2 (evalK w s) (evalK w t)

def evalC (w : KWorld) : CTerm → Mat
  | .act k => w.act (evalK w k)
  | .comp u v => w.mmul (evalC w u) (evalC w v)

/-- The theory of algebraic cycles the term language rests on, as closure properties of two predicates (algebraic
classes on `X × X`, algebraic correspondences of `X`). -/
structure Algebraicity (w : KWorld) where
  algK : Mat → Prop
  algC : Mat → Prop
  diag : algK w.diag
  fdiag : ∀ s, algK (evalK w (.fdiag s))
  pull₁ : ∀ a, algK (evalK w (.pull₁ a))
  pull₂ : ∀ a, algK (evalK w (.pull₂ a))
  add : ∀ γ δ, algK γ → algK δ → algK (madd γ δ)
  cup : ∀ γ δ, algK γ → algK δ → algK (w.cup2 γ δ)
  act : ∀ γ, algK γ → algC (w.act γ)
  comp : ∀ A B, algC A → algC B → algC (w.mmul A B)

theorem class_algebraic {w : KWorld} (A : Algebraicity w) : ∀ k : KTerm, A.algK (evalK w k)
  | .diag => A.diag
  | .fdiag s => A.fdiag s
  | .pull₁ a => A.pull₁ a
  | .pull₂ a => A.pull₂ a
  | .add s t => A.add _ _ (class_algebraic A s) (class_algebraic A t)
  | .cup s t => A.cup _ _ (class_algebraic A s) (class_algebraic A t)

/-- **Generation preserves algebraicity.** Every correspondence of the term language is algebraic. -/
@[gaimua_req "GM-TGD-005"]
theorem term_algebraic {w : KWorld} (A : Algebraicity w) : ∀ c : CTerm, A.algC (evalC w c)
  | .act k => A.act _ (class_algebraic A k)
  | .comp u v => A.comp _ _ (term_algebraic A u) (term_algebraic A v)

/-- The target `T` is the inverse of `L^{d−i}: Hⁱ → H^{2d−i}` for every `i < d` and zero on `H^{≤d}`: on a basis
vector of degree `k > d`, `L^{k−d} (T e) = e`; of degree `k < d`, `T (L^{d−k} e) = e`; of degree `k ≤ d`, `T e = 0`. -/
def checkLambda (w : KWorld) (L T : Mat) (d : Nat) : Bool :=
  w.degOf w.top == 2 * d && T.length == w.n && T.all (·.length == w.n) &&
    w.idx.all fun e =>
      let k := w.degOf e
      (if d < k then mulVec (w.mpow L (k - d)) (mulVec T (w.basis e)) == w.basis e else true) &&
      (if k < d then mulVec T (mulVec (w.mpow L (d - k)) (w.basis e)) == w.basis e else true) &&
      (if k ≤ d then isZero (mulVec T (w.basis e)) else true)

/-- **Soundness of `checkLambda`.** -/
@[gaimua_req "GM-TGD-005"]
theorem lambda_sound (w : KWorld) (L T : Mat) (d : Nat) (h : checkLambda w L T d = true) :
    ∀ e ∈ w.idx,
      (d < w.degOf e → mulVec (w.mpow L (w.degOf e - d)) (mulVec T (w.basis e)) = w.basis e) ∧
      (w.degOf e < d → mulVec T (mulVec (w.mpow L (d - w.degOf e)) (w.basis e)) = w.basis e) ∧
      (w.degOf e ≤ d → isZero (mulVec T (w.basis e)) = true) := by
  intro e he
  simp only [checkLambda, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  have h' := h.2 e he
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · simpa [hk] using h'.1.1
  · simpa [hk] using h'.1.2
  · simpa [hk] using h'.2

def flat (A : Mat) : Vec := A.flatten

/-- The target is the combination with coefficients `c` of the correspondences of the terms. -/
def checkB (w : KWorld) (L : CTerm) (T : Mat) (d : Nat) (terms : List CTerm) (c : Vec) : Bool :=
  w.checkWorld && checkLambda w (evalC w L) T d && c.length == terms.length &&
    combo (terms.map fun t => flat (evalC w t)) c (w.n * w.n) == flat T

/-- **The finite form of conjecture B for a world.** An accepted `checkB` gives the target as a ℚ-combination of
correspondences each of which is algebraic under `Algebraicity`, and the target is the operator `Λ`. -/
@[gaimua_req "GM-TGD-005"]
theorem b_sound (w : KWorld) (A : Algebraicity w) (L : CTerm) (T : Mat) (d : Nat) (terms : List CTerm) (c : Vec)
    (h : checkB w L T d terms c = true) :
    (∀ t ∈ terms, A.algC (evalC w t)) ∧ combo (terms.map fun t => flat (evalC w t)) c (w.n * w.n) = flat T ∧
      checkLambda w (evalC w L) T d = true := by
  simp only [checkB, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨fun t _ => term_algebraic A t, h.2, h.1.1.2⟩

/-! ## The language up to a bound, and its gap -/

/-- The class terms with at most `k` cup products over the first `m` declared classes and the `f` factor diagonals. -/
def ktermsUpTo (m f : Nat) : Nat → List KTerm
  | 0 => .diag :: ((List.range f).map .fdiag ++ (List.range m).map .pull₁ ++ (List.range m).map .pull₂)
  | k + 1 =>
    let s := ktermsUpTo m f k
    s ++ s.flatMap fun a => s.map fun b => .cup a b

/-- The correspondence terms: the action of every class term with at most `k` cup products, and the composites of
two of them when `comp` is set. -/
def ctermsUpTo (m f k : Nat) (comp : Bool) : List CTerm :=
  let base := (ktermsUpTo m f k).map .act
  if comp then base ++ base.flatMap fun a => base.map fun b => .comp a b else base

/-- A **language gap**: a dual certificate that the target is not a combination of any term of the language up to
the bound. -/
def checkLanguageGap (w : KWorld) (m f k : Nat) (comp : Bool) (T : Mat) (dual : Vec) : Bool :=
  w.checkWorld && Attack.checkSpan ((ctermsUpTo m f k comp).map fun t => flat (evalC w t)) (w.n * w.n) (flat T) dual

/-- **Soundness of a language gap.** No combination of the terms of the language up to the bound reaches the
target: the language must be extended (GMLS forges a new construction, admitted as a world declaration). -/
@[gaimua_req "GM-TGD-005"]
theorem language_gap_sound (w : KWorld) (m f k : Nat) (comp : Bool) (T : Mat) (dual : Vec)
    (h : checkLanguageGap w m f k comp T dual = true) :
    ∀ c : Vec, c.length = (ctermsUpTo m f k comp).length →
      combo ((ctermsUpTo m f k comp).map fun t => flat (evalC w t)) c (w.n * w.n) ≠ flat T := by
  simp only [checkLanguageGap, Bool.and_eq_true] at h
  intro c hc
  exact Attack.span_sound _ _ _ _ h.2 c (by simpa using hc)

/-! ## Controls (decided by the kernel) -/

/-- `P¹`, the curve of genus 1 and their product are admitted worlds: their diagonals act as the identity. -/
@[gaimua_req "GM-TGD-005"]
theorem worlds_admitted :
    (KWorld.proj 1).checkWorld = true ∧ (KWorld.curve 1).checkWorld = true ∧
      (WTerm.prod (.curve 1) (.proj 1)).eval.checkWorld = true := by decide +kernel

/-- The elliptic curve as an abelian variety of dimension 1 is an admitted world, and so is its extension by the
pullback of `θ` along the group law; an extension of a world without a group law is refused. -/
@[gaimua_req "GM-TGD-005"]
theorem abelian_worlds :
    (WTerm.abelian 1).eval.checkWorld = true ∧ (WTerm.extend (.abelian 1) (.pull .add 1)).eval.checkWorld = true ∧
      (WTerm.extend (.proj 1) (.pull .add 1)).eval.checkWorld = false := by decide +kernel

/-- A world whose "diagonal" does not act as the identity is refused. -/
@[gaimua_req "GM-TGD-005"]
theorem bad_diagonal_refused : ({ KWorld.proj 1 with diag := [[1, 0], [0, 1]] } : KWorld).checkWorld = false := by
  decide +kernel

/-- A curve whose diagonal ignores the sign of `bᵢ ∪ aᵢ` is refused. -/
@[gaimua_req "GM-TGD-005"]
theorem unsigned_curve_refused :
    ({ KWorld.curve 1 with diag := [[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]] } : KWorld).checkWorld =
      false := by decide +kernel

/-- On `P¹`, `Λ` maps `h ↦ 1`: it is the exterior product `1 × 1` (the class of `X × X`, acting by `x ↦ (∫ x) 1`),
the term `act (pr₁*1 ∪ pr₂*1)`. -/
@[gaimua_req "GM-TGD-005"]
theorem p1_b : checkB (KWorld.proj 1) (.act (.cup .diag (.pull₁ 1))) [[0, 1], [0, 0]] 1
    [.act (.cup (.pull₁ 0) (.pull₂ 0))] [1] = true := by decide +kernel

/-- The exterior product `h × h` acts by `1 ↦ h`, as `L` does, not as `Λ` (a negative control). -/
@[gaimua_req "GM-TGD-005"]
theorem p1_b_wrong_exterior : checkB (KWorld.proj 1) (.act (.cup .diag (.pull₁ 1))) [[0, 1], [0, 0]] 1
    [.act (.cup (.pull₁ 1) (.pull₂ 1))] [1] = false := by decide +kernel

/-- The diagonal alone does not give `Λ` (a negative control). -/
@[gaimua_req "GM-TGD-005"]
theorem p1_b_diagonal_only :
    checkB (KWorld.proj 1) (.act (.cup .diag (.pull₁ 1))) [[0, 1], [0, 0]] 1 [.act .diag] [1] = false := by
  decide +kernel

end GaiMua.Discover
