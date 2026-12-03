module

public import GaiMua.Core.Kernel.LinAlg
public import GaiMua.Core.Math.Finite

/-!
# Chapter 30: L1 and L2, the sheaf embedding and descent attention, exactly over ℚ

A cellular sheaf on the nerve of the selected cover: a stalk `ℚ^{d_c}` at each cell and a generating restriction
`ρ_{c→c'}` (a `d_{c'} × d_c` matrix) on each face relation. Nothing here is trained; the checks accept or refuse the
committed data, and the operators are the exact ones the layers apply.

**Functoriality by construction (`[GM-TOP-020]`).** Only the generating restrictions are stored. The restriction
along a composite inclusion is *defined* as the composite along its path (`restrictPath`), so the presheaf identity
holds identically (`restrictPath_append`: the functoriality residual is zero) and a composite registered as an
independent parameter is refused (`F-SHF-COMPOSITE-PARAMETERISED`).

**The schedule and the frame (`[GM-TOP-021]`).** Every edge stalk is strictly smaller than both vertex stalks it
joins, and every restriction is a point of the Stiefel manifold: its rows are orthonormal, `ρ ρᵀ = I`, checked
exactly.

**The transport (`[GM-TOP-032]`).** `P_{j→i} x = ρ_{i→e}ᵀ (ρ_{j→e} x)` is applied as its two factors, a restriction
followed by the adjoint inclusion, and never formed as a matrix; `transport_adjoint` is the statement that it is
that composite: `⟨y, P_{j→i} x⟩ = ⟨ρ_{i→e} y, ρ_{j→e} x⟩`.

**Disagreement, links and the ring (`[GM-TOP-042]`, `[GM-TOP-041]`, `[GM-TOP-037]`).** The disagreement
instrument reads the pre-aggregation buffer of overlap readings, never the aggregated output; two heads are compared
only through the declared link into the shared output stalk; a head uses the coefficient ring declared at L0.
-/

@[expose] public section

namespace GaiMua.Sheaf

open LinAlg Finite

/-- A generating restriction from cell `src` to cell `tgt`. -/
structure Restriction where
  src : String
  tgt : String
  map : Mat

structure Embedding where
  /-- each cell with its stalk dimension and its dimension as a cell of the nerve (0 vertex, 1 edge, 2 triangle) -/
  cells : List (String × Nat × Nat)
  restrictions : List Restriction

namespace Embedding

def width (E : Embedding) (c : String) : Nat := ((E.cells.lookup c).map (·.1)).getD 0
def level (E : Embedding) (c : String) : Option Nat := (E.cells.lookup c).map (·.2)

def find? (E : Embedding) (s t : String) : Option Mat :=
  (E.restrictions.find? fun r => r.src == s && r.tgt == t).map (·.map)

/-- The restriction along a path of cells `c₀ → c₁ → ⋯`, the composite of the generating restrictions. -/
def restrictPath (E : Embedding) : List String → Vec → Option Vec
  | a :: b :: rest, x => do let m ← E.find? a b; E.restrictPath (b :: rest) (mulVec m x)
  | _, x => some x

end Embedding

/-- Row-orthonormality, `ρ ρᵀ = I`, decided exactly. -/
def stiefel (m : Mat) : Bool :=
  m.zipIdx.all fun (r, i) => m.zipIdx.all fun (s, j) => dot r s == (if i == j then 1 else 0)

/-- The validation of a committed embedding. -/
@[gaimua_req "GM-TOP-020" "GM-TOP-021"]
def validate (E : Embedding) (composites : List (String × String)) : R Unit := do
  need composites.isEmpty "F-SHF-COMPOSITE-PARAMETERISED"
    "a composite restriction is not a parameter: it is the composite of the generating restrictions along its path"
  need (decide (E.cells.map (·.1)).Nodup && E.cells.all (·.2.1 > 0)) "F-SHF-SCHEDULE-VIOLATED"
    "every cell is declared once with a positive stalk dimension"
  E.restrictions.forM fun r => do
    let ls ← (E.level r.src).elim (.error ("F-SHF-SCHEDULE-VIOLATED", s!"{r.src} is not a cell")) pure
    let lt ← (E.level r.tgt).elim (.error ("F-SHF-SCHEDULE-VIOLATED", s!"{r.tgt} is not a cell")) pure
    need (lt == ls + 1) "F-SHF-COMPOSITE-PARAMETERISED"
      s!"{r.src} → {r.tgt} is not a face relation; a longer inclusion is the composite along its path"
    need (r.map.length == E.width r.tgt && r.map.all (·.length == E.width r.src)) "F-SHF-SCHEDULE-VIOLATED"
      s!"the restriction {r.src} → {r.tgt} is not a {E.width r.tgt} × {E.width r.src} matrix"
    need (E.width r.tgt < E.width r.src) "F-SHF-SCHEDULE-VIOLATED"
      s!"the stalk of {r.tgt} is not strictly smaller than the stalk of {r.src}"
    need (stiefel r.map) "F-SHF-NOT-STIEFEL"
      s!"the rows of {r.src} → {r.tgt} are not orthonormal: ρ ρᵀ ≠ I"

/-- **Functoriality by construction.** The restriction along a concatenated path is the composite of the
restrictions along its pieces, so the presheaf identity holds identically and its residual is zero. -/
@[gaimua_req "GM-TOP-020"]
theorem restrictPath_append (E : Embedding) : ∀ (p : List String) (c : String) (q : List String) (x : Vec),
    E.restrictPath (p ++ c :: q) x = (E.restrictPath (p ++ [c]) x).bind (E.restrictPath (c :: q))
  | [], c, q, x => by simp [Embedding.restrictPath]
  | [a], c, q, x => by
    simp only [List.cons_append, List.nil_append, Embedding.restrictPath]
    cases E.find? a c <;> rfl
  | a :: b :: p, c, q, x => by
    simp only [List.cons_append, Embedding.restrictPath]
    cases E.find? a b with
    | none => rfl
    | some m =>
      have := restrictPath_append E (b :: p) c q (mulVec m x)
      simpa [List.cons_append, Option.bind] using this

/-! ## The transport, factorised -/

/-- `P_{j→i} x = ρ_iᵀ (ρ_j x)`: the restriction to the overlap followed by the adjoint inclusion. -/
def transport (ρi ρj : Mat) (di : Nat) (x : Vec) : Vec := tmul ρi (mulVec ρj x) di

/-- **The transport is the composite of its factors.** `⟨y, P_{j→i} x⟩ = ⟨ρ_i y, ρ_j x⟩`. -/
@[gaimua_req "GM-TOP-032"]
theorem transport_adjoint (ρi ρj : Mat) (x y : Vec) (hr : ∀ r ∈ ρi, r.length = y.length)
    (hl : ρi.length = (mulVec ρj x).length) :
    dot (transport ρi ρj y.length x) y = dot (mulVec ρi y) (mulVec ρj x) := by
  unfold transport
  rw [← dot_mulVec ρi (mulVec ρj x) y hr hl, dot_comm]

/-- `[GM-TOP-032]`: a materialised transport is refused; the factorised one is applied. -/
@[gaimua_req "GM-TOP-032"]
def applyTransport (materialised : Bool) (ρi ρj : Mat) (di : Nat) (x : Vec) : R Vec := do
  need (!materialised) "F-SHF-TRANSPORT-MATERIALISED"
    "the composite transport is not formed as a matrix; it is applied as a restriction followed by an adjoint inclusion"
  pure (transport ρi ρj di x)

/-! ## The pre-aggregation buffer, and the aggregate -/

/-- One overlap reading in the buffer: the edge, and the two restricted sections on it. -/
structure Reading where
  edge : String
  mine : Vec
  theirs : Vec

/-- The disagreement in the buffer: `Σ_e ‖ρ_{j→e} x_j − ρ_{i→e} x_i‖²`. -/
def disagreement (buffer : List Reading) : Rat :=
  (buffer.map fun r => normSq (vsub r.theirs r.mine)).sum

/-- `[GM-TOP-042]`: the instrument reads the buffer; a probe on the aggregated output is refused. -/
@[gaimua_req "GM-TOP-042"]
def measureDisagreement (source : String) (buffer : List Reading) : R Rat := do
  need (source == "PreAggregationBuffer") "F-SHF-PROBE-ON-AGGREGATE"
    "the aggregate has a kernel of positive dimension and records neither a contradiction nor its absence; the disagreement is read from the pre-aggregation buffer"
  need (buffer.all fun r => r.mine.length == r.theirs.length) "F-SHF-PROBE-ON-AGGREGATE"
    "each reading carries both restricted sections in the edge stalk"
  pure (disagreement buffer)

/-- The aggregate at a vertex: `Σ_j w_j P_{j→i} x_j`, with non-negative weights summing to one. -/
def aggregate (di : Nat) (terms : List (Rat × Vec)) : Vec :=
  terms.foldl (fun acc (w, v) => vadd acc (smul w v)) (zeros di)

def rowStochastic (ws : List Rat) : Bool := ws.all (0 ≤ ·) && ws.sum == 1

/-! ## Two heads, and the ring -/

/-- The declared link of a head: the restriction to the common refinement and the output projection. -/
structure Link where
  restrict : Mat
  project : Mat

/-- `[GM-TOP-041]`: the head-consistency defect, taken in the shared output stalk through the declared links. -/
@[gaimua_req "GM-TOP-041"]
def headDefect (la lb : Option Link) (ya yb : Vec) : R Rat := do
  let some a := la | .error ("F-SHF-LINK-UNDECLARED", "the first head has no declared link; comparing through an undeclared identification leaves only the difference of norms")
  let some b := lb | .error ("F-SHF-LINK-UNDECLARED", "the second head has no declared link; comparing through an undeclared identification leaves only the difference of norms")
  need (a.restrict.all (·.length == ya.length) && b.restrict.all (·.length == yb.length)) "F-SHF-LINK-UNDECLARED"
    "a link restriction does not act on its head's stalk"
  need (a.project.all (·.length == a.restrict.length) && b.project.all (·.length == b.restrict.length) &&
    a.project.length == b.project.length) "F-SHF-LINK-UNDECLARED"
    "the two output projections do not land in one shared output stalk"
  pure (normSq (vsub (mulVec a.project (mulVec a.restrict ya)) (mulVec b.project (mulVec b.restrict yb))))

/-- `[GM-TOP-037]`: a head uses the ring declared at L0. -/
@[gaimua_req "GM-TOP-037"]
def checkRing (base head : String) : R Unit :=
  need (head == base) "F-SHF-SECOND-RING"
    s!"the head declares {head}, the base declared {base}: a second ring creates two almost categories"

end GaiMua.Sheaf
