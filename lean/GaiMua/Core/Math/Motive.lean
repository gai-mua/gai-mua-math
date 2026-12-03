module

public import GaiMua.Core.Kernel.LinAlg
public import GaiMua.Core.Math.Finite

/-!
# Chapter 17 and Chapter 62: finite diagrams, realisations and their comparison, exactly over ℚ

Everything here is a finite proxy, and its type says so (`[GM-MTH-009]`, `[GM-MUE-002]`): the diagram is a
`finite_nori_style_diagram` proxy, never a motive, and a request to label it with a motivic name is refused.

* **ALG-039** (`[GM-ALG-064]`): a finite typed diagram — vertices with dimensions, edges, path relations — within
  declared bounds.
* **ALG-040** (`[GM-ALG-066]`): a realisation assigns a matrix to each edge; it is accepted only when every matrix
  has the shape of its edge and every path relation holds exactly (`realisation_sound`). Rationals are exact; a
  floating value cannot be expressed in the input.
* **ALG-041** (`[GM-MUE-041]`, `[GM-ALG-065]`): two realisations with comparison matrices at the vertices are
  compatible on the faces they were checked on when `R₂(e) C(s) = C(t) R₁(e)` for every edge; otherwise the exact
  residue at the first failing face is returned. Compatibility is never read as an equivalence of realisations.
* **ALG-045** (`[GM-MUE-007]`, `[GM-ALG-069]`): an idempotent is accepted only when `E² = E` exactly; the facade it
  presents is marked a proxy.
* **ALG-050** (`[GM-MUE-005]`, `[GM-ALG-074]`): incompatible realisations are recorded as a typed non-equivalence
  with its witness and scope; averaging, reconciling and selecting are refused.
-/

@[expose] public section

namespace GaiMua.Motive

open LinAlg Finite

def mm (A B : Mat) : Mat := A.map fun r => (List.range ((B.getD 0 []).length)).map fun j => dot r (B.map (·.getD j 0))

def eye (d : Nat) : Mat := (List.range d).map fun i => (List.range d).map fun j => if i == j then 1 else 0

def shapeOk (A : Mat) (rows cols : Nat) : Bool := A.length == rows && A.all (·.length == cols)

structure Edge where
  id : String
  src : String
  tgt : String

structure Diagram where
  vertices : List (String × Nat)
  edges : List Edge
  relations : List (String × List String × List String)

def Diagram.dim (D : Diagram) (v : String) : Nat := (D.vertices.lookup v).getD 0
def Diagram.edge? (D : Diagram) (e : String) : Option Edge := D.edges.find? (·.id == e)

/-- A path is composable from `s`: consecutive edges meet. Returns its target. -/
def pathEnd (D : Diagram) (s : String) (p : List String) : Option String :=
  p.foldl (fun acc e => acc.bind fun v => (D.edge? e).bind fun ed => if ed.src == v then some ed.tgt else none) (some s)

/-- ALG-039: the typed finite diagram, within its bounds. -/
@[gaimua_req "GM-ALG-064" "GM-MUE-002"]
def checkDiagram (D : Diagram) (maxVertices maxEdges : Nat) : R Unit := do
  need (D.vertices.length ≤ maxVertices && D.edges.length ≤ maxEdges) "F-MOT-BOUND-ABSENT" "the diagram exceeds its declared bounds"
  need (decide (D.vertices.map (·.1)).Nodup && decide (D.edges.map (·.id)).Nodup) "F-MOT-COMPARISON-UNRECORDED"
    "a vertex or an edge is declared twice"
  need (D.edges.all fun e => (D.vertices.lookup e.src).isSome && (D.vertices.lookup e.tgt).isSome) "F-MOT-COMPARISON-UNRECORDED"
    "an edge names an undeclared vertex"
  need (D.relations.all fun (s, p, q) => (pathEnd D s p).isSome && pathEnd D s p == pathEnd D s q) "F-MOT-COMPARISON-UNRECORDED"
    "a path relation compares paths that do not compose or do not share their ends"

/-- `[GM-ALG-064]`: a finite diagram keeps its proxy designation and is not labelled with the name of a motivic
object. -/
@[gaimua_req "GM-ALG-064"]
def checkLabel (label : Option String) : R Unit :=
  need (!label.any (["motive", "Motive", "ChowMotive", "MixedMotive"].contains ·)) "F-MOT-NAME-OVERREACH"
    "a finite diagram is not labelled with the name of a motivic object"

/-- The matrix of a composable path from `s` (edges applied first to last). -/
def pathMatrix (D : Diagram) (Rz : List (String × Mat)) (s : String) (p : List String) : Mat :=
  p.foldl (fun M e => mm ((Rz.lookup e).getD []) M) (eye (D.dim s))

/-- ALG-040: a realisation, its shapes and its relations checked exactly. -/
@[gaimua_req "GM-ALG-066"]
def checkRealisation (D : Diagram) (Rz : List (String × Mat)) : R Unit := do
  need (D.edges.all fun e => match Rz.lookup e.id with
      | some m => shapeOk m (D.dim e.tgt) (D.dim e.src)
      | none => false) "F-MOT-COMPARISON-UNRECORDED" "an edge has no matrix, or one of the wrong shape"
  match D.relations.find? (fun (s, p, q) => pathMatrix D Rz s p != pathMatrix D Rz s q) with
  | some (s, _, _) => throw ("F-MOT-FINITE-AS-EQUIVALENT", s!"a path relation from {s} fails exactly in the realisation")
  | none => pure ()

/-- An accepted realisation satisfies every path relation exactly. -/
@[gaimua_req "GM-ALG-066"]
theorem realisation_sound (D : Diagram) (Rz : List (String × Mat)) (h : checkRealisation D Rz = .ok ()) :
    ∀ r ∈ D.relations, pathMatrix D Rz r.1 r.2.1 = pathMatrix D Rz r.1 r.2.2 := by
  unfold checkRealisation at h
  obtain ⟨-, h⟩ := need_bind_ok h
  split at h
  · cases h
  · rename_i hn
    intro r hr
    have := List.find?_eq_none.mp hn r hr
    simpa using this

/-- ALG-041's domain: both realisations assign a matrix to every edge and the comparison to every vertex. -/
@[gaimua_req "GM-ALG-065"]
def total (D : Diagram) (R1 R2 C : List (String × Mat)) : Bool :=
  D.edges.all (fun e => (R1.lookup e.id).isSome && (R2.lookup e.id).isSome) && D.vertices.all fun (v, _) => (C.lookup v).isSome

/-- ALG-041: the first failing face `R₂(e) C(s) ≠ C(t) R₁(e)`, with its residue, or none. -/
@[gaimua_req "GM-MUE-041" "GM-ALG-065"]
def failingFace (D : Diagram) (R1 R2 C : List (String × Mat)) : Option (String × Mat) :=
  D.edges.findSome? fun e =>
    let l := mm ((R2.lookup e.id).getD []) ((C.lookup e.src).getD [])
    let r := mm ((C.lookup e.tgt).getD []) ((R1.lookup e.id).getD [])
    if l == r then none else some (e.id, List.zipWith vsub l r)

/-- A compatible verdict: every checked face commutes exactly. -/
@[gaimua_req "GM-MUE-041"]
theorem compatible_faces (D : Diagram) (R1 R2 C : List (String × Mat)) (h : failingFace D R1 R2 C = none) :
    ∀ e ∈ D.edges, mm ((R2.lookup e.id).getD []) ((C.lookup e.src).getD []) =
      mm ((C.lookup e.tgt).getD []) ((R1.lookup e.id).getD []) := by
  intro e he
  have := List.findSome?_eq_none_iff.mp h e he
  revert this
  simp only
  split
  · rename_i heq; intro _; simpa using heq
  · simp

/-- ALG-045: an exact idempotent. -/
@[gaimua_req "GM-MUE-007" "GM-ALG-069"]
def checkIdempotent (E : Mat) (n : Nat) : R Unit := do
  need (shapeOk E n n) "F-MOT-APPROX-PROJECTOR" "the matrix is not square of the declared size"
  need (mm E E == E) "F-MOT-APPROX-PROJECTOR" "E^2 is not E exactly: an approximate idempotent is not a projector"

@[gaimua_req "GM-MUE-007" "GM-ALG-069"]
theorem idempotent_sound (E : Mat) (n : Nat) (h : checkIdempotent E n = .ok ()) : mm E E = E := by
  unfold checkIdempotent at h
  obtain ⟨-, h⟩ := need_bind_ok h
  simpa using need_ok h

def trace (E : Mat) : Rat := ((List.range E.length).map fun i => (E.getD i []).getD i 0).foldl (· + ·) 0

/-- `[GM-MUE-005]`: a disagreement is recorded, never resolved. -/
@[gaimua_req "GM-MUE-005" "GM-ALG-074"]
def resolveDisagreement (how : String) : R Unit :=
  if how == "record" then .ok ()
  else .error ("F-MOT-DISAGREEMENT-RECONCILED", s!"incompatible realisations are recorded as a typed non-equivalence; '{how}' is refused")

end GaiMua.Motive
