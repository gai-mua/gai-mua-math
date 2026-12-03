module

public import GaiMua.Core.Kernel.LinAlg
public import GaiMua.Core.Math.Site
public import GaiMua.Core.Bytes.Sha256

/-!
# Chapter 34: L7, holonomy, and L8, change of base, exactly over ℚ

**Holonomy.** The nerve carries a transport on each oriented edge, a rational `d × d` matrix.

* The invariant is computed on orthogonal transports only (`Mᵀ M = I` exactly, `[GM-TOP-113]`); a singular or
  non-orthogonal transport is refused, since the holonomy of a semigroup is not a group.
* The generating set is the set of fundamental cycles of the spanning tree grown from the recorded base vertex, and
  the tree and base are part of the certificate (`[GM-TOP-114]`).
* The verdict is ternary (`[GM-TOP-120]`). `CertifiedVirtuallyAbelian` is emitted only with an exact witness: the
  closure of the holonomies under products, computed within a bound, contains the identity and the generators and
  is closed under products, so the generated group is finite and therefore virtually abelian
  (`closure_witness_sound`). Otherwise the verdict is `Undetermined` with the budget recorded (`[GM-TOP-121]`); a
  free verdict needs an exact ping-pong witness, which version 1.0.0 does not construct, so it is never emitted.
  With stalk dimension below three a free verdict is unreachable by construction and the report says so
  (`[GM-TOP-122]`).
* Transports compose only through the typed scan (`[GM-TOP-117]`): matching stalk digests, site version,
  coefficient field and checkpoint, never on dimension agreement alone.

**Change of base.** A corpus extension is admitted only when the previous atom set is downward closed in the new
order (`[GM-TOP-127]`, `extension_sound`); a tokenisation change transports a guarantee only along a refining
alignment, in its verified direction (`[GM-TOP-128]`).
-/

@[expose] public section

namespace GaiMua.Holonomy

open LinAlg Finite Site

def identity (d : Nat) : Mat := (List.range d).map fun i => (List.range d).map fun j => if i == j then 1 else 0

def transpose (A : Mat) (d : Nat) : Mat := (List.range d).map fun j => A.map (·.getD j 0)

def matMul (A B : Mat) (d : Nat) : Mat := A.map fun r => (transpose B d).map (dot r)

def square (A : Mat) (d : Nat) : Bool := A.length == d && A.all (·.length == d)

/-- `[GM-TOP-113]`: an exact orthogonal transport. The invariant is computed only on such transports, so the
exported distance to the polar factors is exactly zero; a non-orthogonal transport is refused. -/
@[gaimua_req "GM-TOP-113"]
def orthogonal (A : Mat) (d : Nat) : Bool := square A d && matMul (transpose A d) A d == identity d

/-! ## The generating set -/

structure Edge where
  src : Nat
  tgt : Nat
  transport : Mat

/-- The parent edge of each vertex in the spanning tree grown from `base` (breadth first, `fuel` rounds). -/
def tree (vs : List Nat) (es : List Edge) (base : Nat) : List (Nat × Nat) :=
  let step (acc : List (Nat × Nat)) : List (Nat × Nat) :=
    acc ++ ((List.range es.length).filterMap fun k =>
      let e := es.getD k ⟨0, 0, []⟩
      if (acc.lookup e.src).isSome && (acc.lookup e.tgt).isNone then some (e.tgt, k)
      else if (acc.lookup e.tgt).isSome && (acc.lookup e.src).isNone then some (e.src, k)
      else none).eraseDups.foldl (fun a (v, k) => if (a.lookup v).isSome then a else a ++ [(v, k)]) []
  (List.range vs.length).foldl (fun acc _ => step acc) [(base, es.length)]

/-- The transport from the base to a vertex along the tree. -/
def toBase (es : List Edge) (t : List (Nat × Nat)) (d : Nat) (base : Nat) : Nat → Nat → Mat
  | 0, _ => identity d
  | fuel + 1, v =>
    if v == base then identity d else
    match t.lookup v with
    | some k =>
      let e := es.getD k ⟨0, 0, []⟩
      if e.tgt == v then matMul e.transport (toBase es t d base fuel e.src) d
      else matMul (transpose e.transport d) (toBase es t d base fuel e.tgt) d
    | none => identity d

/-- The holonomy of the fundamental cycle of each edge outside the tree, at the base. -/
def generators (vs : List Nat) (es : List Edge) (base d : Nat) : List Mat :=
  let t := tree vs es base
  let treeEdges := t.map (·.2)
  (List.range es.length).filter (!treeEdges.contains ·) |>.map fun k =>
    let e := es.getD k ⟨0, 0, []⟩
    let a := toBase es t d base (vs.length + 1) e.src
    let b := toBase es t d base (vs.length + 1) e.tgt
    matMul (transpose b d) (matMul e.transport a d) d

/-- `[GM-TOP-114]`: the record the generating set is derived from, in canonical form: the base vertex, the spanning
tree (vertex, parent edge) and the edges outside it, whose fundamental cycles are the generators. -/
@[gaimua_req "GM-TOP-114"]
def generatingRecord (vs : List Nat) (es : List Edge) (base : Nat) : String :=
  let t := tree vs es base
  let treeEdges := t.map (·.2)
  let cycles := (List.range es.length).filter (!treeEdges.contains ·)
  s!"GAI-MUA/HOLONOMY-GENERATORS/v1|base={base}|tree={t}|cycles={cycles}|edges={es.map fun e => (e.src, e.tgt)}"

/-- The digest of the generating record, carried by the certificate. -/
@[gaimua_req "GM-TOP-114"]
def generatingDigest (vs : List Nat) (es : List Edge) (base : Nat) : String :=
  Hex.encode (Sha256.hash (generatingRecord vs es base).toUTF8)

/-! ## The grading (`[GM-TOP-118]`, `[GM-TOP-119]`) -/

def isZeroMat (A : Mat) : Bool := A.all fun r => r.all (· == 0)

/-- `N` is nilpotent (`N^d = 0`) and commutes with every transport. -/
def certifiedNilpotent (N : Mat) (ts : List Mat) (d : Nat) : Bool :=
  square N d && isZeroMat ((List.range d).foldl (fun P _ => matMul P N d) (identity d)) &&
    ts.all fun T => square T d && matMul N T d == matMul T N d

/-- `[GM-TOP-118]`, `[GM-TOP-119]`: the grading authority of a graded record. Without one the record is open and the
verdict undetermined; an index is never a birth index; a filtration is never read off an orthogonal transport. -/
@[gaimua_req "GM-TOP-119" "GM-TOP-118"]
def grading (authority : String) (N : Mat) (ts : List Mat) (d : Nat) : R String :=
  match authority with
  | "LayerIndex" | "HeadIndex" | "CoordinateBlock" => .error ("F-HOL-INDEX-SUBSTITUTED",
      s!"a {authority} is not a birth index; without a grading authority the record is open")
  | "OrthogonalTransport" => .error ("F-HOL-FILTRATION-EXTRACTED",
      "a deployed orthogonal transport has no non-trivial monodromy filtration; the report would concern the identity")
  | "CertifiedNilpotent" =>
    if certifiedNilpotent N ts d then .ok "CertifiedNilpotent"
    else .error ("F-HOL-FILTRATION-EXTRACTED", "the nilpotent is not nilpotent or does not commute with every transport")
  | "DeclaredDepth" => .ok "DeclaredDepth"
  | _ => .ok "Open"

/-- **A certified grading rests on a checked nilpotent.** -/
@[gaimua_req "GM-TOP-118"]
theorem grading_nilpotent (N : Mat) (ts : List Mat) (d : Nat) (h : grading "CertifiedNilpotent" N ts d = .ok "CertifiedNilpotent") :
    certifiedNilpotent N ts d = true := by
  simp only [grading] at h
  split at h
  · assumption
  · cases h

/-! ## The verdict -/

def closeStep (gens : List Mat) (d : Nat) (S : List Mat) : List Mat :=
  (S ++ S.flatMap fun a => gens.map fun g => matMul a g d).eraseDups

/-- The products of the generators, up to `rounds` rounds and a size bound. -/
def closure (gens : List Mat) (d rounds bound : Nat) : List Mat :=
  (List.range rounds).foldl (fun S _ => if S.length > bound then S else closeStep gens d S) [identity d]

/-- The witness check: the set contains the identity and the generators and is closed under products. -/
def closedGroup (gens S : List Mat) (d : Nat) : Bool :=
  S.contains (identity d) && gens.all S.contains && S.all fun a => S.all fun b => S.contains (matMul a b d)

inductive Verdict where
  | certifiedVirtuallyAbelian (order : Nat)
  | undetermined (reason : String)

/-- `[GM-TOP-120]`, `[GM-TOP-121]`, `[GM-TOP-122]`: the ternary verdict, with an exact witness or none. -/
@[gaimua_req "GM-TOP-120" "GM-TOP-121" "GM-TOP-122" "GM-TOP-124"]
def verdict (gens : List Mat) (d : Nat) (bound : Nat) : Verdict × List Mat :=
  let S := closure gens d (bound + 1) bound
  if closedGroup gens S d then (.certifiedVirtuallyAbelian S.length, S)
  else (.undetermined s!"no finite closure within {bound} elements; no exact free witness is constructed", [])

/-- A certified verdict carries a finite set containing the identity and the generators and closed under products:
the generated group is that finite group, hence virtually abelian. -/
@[gaimua_req "GM-TOP-120" "GM-TOP-124"]
theorem closure_witness_sound (gens : List Mat) (d b : Nat) (m : Nat) (S : List Mat)
    (h : verdict gens d b = (.certifiedVirtuallyAbelian m, S)) :
    S.contains (identity d) = true ∧ (∀ g ∈ gens, S.contains g = true) ∧
      ∀ x ∈ S, ∀ y ∈ S, S.contains (matMul x y d) = true := by
  unfold verdict at h
  simp only at h
  split at h
  · rename_i hc
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    simp only [closedGroup, Bool.and_eq_true, List.all_eq_true] at hc
    exact ⟨hc.1.1, hc.1.2, hc.2⟩
  · cases h

/-! ## The typed scan -/

structure Record where
  srcDigest : String
  tgtDigest : String
  siteVersion : String
  field : String
  checkpoint : String
  shift : Int
  dim : Nat

/-- `[GM-TOP-117]`: two transports compose only when the schema boundary matches; dimensions alone never suffice. -/
@[gaimua_req "GM-TOP-117"]
def composable (a b : Record) : R Unit := do
  need (a.tgtDigest == b.srcDigest) "F-HOL-UNTYPED-CHAIN" "the target stalk digest of the first is not the source of the second"
  need (a.siteVersion == b.siteVersion && a.field == b.field) "F-HOL-UNTYPED-CHAIN"
    "the two transports differ in site version or coefficient field"
  need (a.checkpoint == b.checkpoint) "F-HOL-UNTYPED-CHAIN" "the two transports come from different checkpoints"
  need (a.dim == b.dim) "F-HOL-UNTYPED-CHAIN" "the stalk dimensions differ"

/-! ## Change of base -/

/-- `[GM-TOP-127]`: the previous atom set is downward closed in the extended order. -/
@[gaimua_req "GM-TOP-127"]
def checkExtension (old : List Nat) (new : Poset) : R Unit := do
  need (old.all new.objects.contains) "F-HOL-NOT-DOWNWARD-CLOSED" "an old atom is missing from the extension"
  need (new.le.all fun e => !old.contains e.2 || old.contains e.1) "F-HOL-NOT-DOWNWARD-CLOSED"
    "a new atom lies below an old one: the old atom set is not downward closed, and the induced morphism is refused"

@[gaimua_req "GM-TOP-127"]
theorem extension_sound (old : List Nat) (new : Poset) (h : checkExtension old new = .ok ()) :
    ∀ e ∈ new.le, e.2 ∈ old → e.1 ∈ old := by
  unfold checkExtension at h
  obtain ⟨-, h⟩ := need_bind_ok h
  have h2 := need_ok h
  intro e he ho
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h2
  rcases h2 e he with x | x
  · simp_all
  · exact x

/-- `[GM-TOP-128]`: an alignment from new atoms to old ones refines when it is total and onto; a merging
retokenisation (an old atom sent to two new ones is a split, a new atom covering two old ones is a merge) transports
a guarantee in no direction until a refining alignment is verified. -/
@[gaimua_req "GM-TOP-128"]
def checkAlignment (oldAtoms newAtoms : List Nat) (align : List (Nat × List Nat)) : R Unit := do
  need (newAtoms.all fun a => ((align.lookup a).map (·.length == 1)).getD false) "F-HOL-MERGING-ALIGNMENT"
    "a new atom is aligned to other than exactly one old atom: the retokenisation merges"
  need (oldAtoms.all fun o => newAtoms.any fun a => (align.lookup a).getD [] == [o]) "F-HOL-MERGING-ALIGNMENT"
    "an old atom has no refining new atom"

end GaiMua.Holonomy
