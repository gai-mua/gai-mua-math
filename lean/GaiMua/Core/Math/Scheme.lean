module

public import GaiMua.Core.Resource
public import GaiMua.Core.Math.Galois
public import GaiMua.Core.Math.Descent

/-!
# Chapter 11 and Chapter 58: the affine fragment of finite 𝔽_p-algebras

The effective fragment is finite-dimensional commutative 𝔽_p-algebras by structure constants (`[GM-MTH-022]`): the
base is a prime field, the normalisation is the structure-constant table, the bound is the dimension. An input
outside it returns `unsupported` with the fragment named.

* **ALG-014** (`[GM-ALG-034]`): a ring map `φ : A → B`, given by the images of the basis, is checked to be a unital
  algebra homomorphism (`isHom`); the affine construction returns `Spec B → Spec A`, reversing the direction
  (`spec_reverses`). A construction preserving the direction is refused.
* **ALG-015** (`[GM-ALG-035]`, `[GM-MTH-024]`): the fibre product over `Spec 𝔽_p` is `Spec (B ⊗ C)`, the pushout of
  rings: the tensor algebra by Kronecker structure constants, returned with both factors, the normalisation, and
  the coprojections `b ↦ b ⊗ 1`, `c ↦ 1 ⊗ c` checked as homomorphisms (the witnesses of the universal property,
  whose uniqueness clause is an obligation). A pullback of rings is refused.
* **Nilpotents** (`[GM-MTH-021]`): the passage to the underlying space loses the nilradical; its dimension is
  computed exactly as the kernel of a Frobenius iterate and listed in the loss column.
* **ALG-016** (`[GM-SIT-001]`, `[GM-SIT-002]`, `[GM-ALG-036]`): a gluing datum has its triple-domain condition
  discharged before the cocycle condition is checked; the cocycle is checked exactly; the four effectivity stages
  are separate, and the glued object is returned only when all four are complete — otherwise the candidate with its
  cocycle proof.
* **ALG-017** (`[GM-MTH-026]`, `[GM-ALG-037]`): a morphism property yields the obligation graph its claim entails;
  no decision is returned.
-/

@[expose] public section

namespace GaiMua.Scheme

open Finite Galois

def isPrime (p : Nat) : Bool := p ≥ 2 && (List.range p).all fun d => d < 2 || p % d != 0

def maxDim : Nat := Resource.algebraDimension

/-- `[GM-MTH-022]`: the declared fragment. -/
@[gaimua_req "GM-MTH-022" "GM-ALG-032"]
def inFragment (A : Algebra) (normalisation : String) : R Unit := do
  need (isPrime A.p) "F-SCH-FRAGMENT-ESCAPE"
    s!"unsupported: the base ring is a prime field F_p; {A.p} is not prime (fragment: structure constants over F_p)"
  need (normalisation == "structure-constants") "F-SCH-FRAGMENT-ESCAPE"
    "unsupported: the fragment accepts presentations normalised to structure constants"
  need (A.n ≤ maxDim) "F-SCH-FRAGMENT-ESCAPE" s!"unsupported: the dimension bound of the fragment is {maxDim} (resource envelope scheme.algebra_dimension)"
  need (A.shaped && A.commutative && A.associative && A.unital) "F-SCH-FRAGMENT-ESCAPE"
    "the structure constants are not a commutative unital associative algebra"

/-! ## ALG-014: ring maps and their spectra -/

/-- `φ(x)` for a coordinate vector `x` of `A`, where `images i` is `φ(eᵢ)` in `B`. -/
def apply (B : Algebra) (images : List (List Nat)) (x : List Nat) : List Nat :=
  (List.range x.length).foldl (fun acc i => B.vadd acc (B.smulV (x.getD i 0) (images.getD i []))) B.zero

/-- `φ` is a unital algebra homomorphism: `φ(1) = 1` and `φ(eᵢ eⱼ) = φ(eᵢ) φ(eⱼ)`. -/
def isHom (A B : Algebra) (images : List (List Nat)) : Bool :=
  A.p == B.p && images.length == A.n && images.all (·.length == B.n) &&
    apply B images A.unit == B.unit.map (· % B.p) &&
    (List.range A.n).all fun i => (List.range A.n).all fun j =>
      apply B images (A.mulV (A.basis i) (A.basis j)) == B.mulV (images.getD i []) (images.getD j [])

structure SpecMorphism where
  source : String
  target : String
  ringMap : String

/-- ALG-014: the affine morphism of a ring map, with the direction reversed. -/
@[gaimua_req "GM-ALG-034" "GM-ALG-032"]
def specOf (A B : Algebra) (nameA nameB : String) (images : List (List Nat)) (preserve : Bool) : R SpecMorphism := do
  need (!preserve) "F-SCH-DIRECTION-PRESERVED" "Spec reverses the direction of a ring map"
  inFragment A "structure-constants"
  inFragment B "structure-constants"
  need (isHom A B images) "F-SCH-FRAGMENT-ESCAPE" "the map is not a unital homomorphism of F_p-algebras"
  pure ⟨s!"Spec {nameB}", s!"Spec {nameA}", s!"{nameA} -> {nameB}"⟩

/-- The spectrum of `A → B` runs from `Spec B` to `Spec A`. -/
@[gaimua_req "GM-ALG-034"]
theorem spec_reverses (A B : Algebra) (a b : String) (im : List (List Nat)) (p : Bool) (m : SpecMorphism)
    (h : specOf A B a b im p = .ok m) : m.source = s!"Spec {b}" ∧ m.target = s!"Spec {a}" := by
  unfold specOf at h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  cases h
  exact ⟨rfl, rfl⟩

/-! ## ALG-015: the fibre product over `Spec 𝔽_p` -/

/-- `B ⊗ C` by Kronecker structure constants; `bᵢ ⊗ cₖ` is coordinate `i · dim C + k`. -/
def tensor (B C : Algebra) : Algebra :=
  let n := B.n * C.n
  let idx (i k : Nat) := i * C.n + k
  let consts := (List.range n).map fun a => (List.range n).map fun b =>
    let (i, k) := (a / C.n, a % C.n)
    let (j, l) := (b / C.n, b % C.n)
    let x := B.c i j
    let y := C.c k l
    (List.range n).map fun t => (x.getD (t / C.n) 0 * y.getD (t % C.n) 0) % B.p
  let unit := (List.range n).map fun t => (B.unit.getD (t / C.n) 0 * C.unit.getD (t % C.n) 0) % B.p
  let _ := idx
  ⟨B.p, n, consts, unit⟩

/-- The coprojections `b ↦ b ⊗ 1` and `c ↦ 1 ⊗ c`, as images of the bases. -/
def coprojB (B C : Algebra) : List (List Nat) :=
  (List.range B.n).map fun i => (List.range (B.n * C.n)).map fun t => if t / C.n == i then C.unit.getD (t % C.n) 0 % B.p else 0

def coprojC (B C : Algebra) : List (List Nat) :=
  (List.range C.n).map fun k => (List.range (B.n * C.n)).map fun t => if t % C.n == k then B.unit.getD (t / C.n) 0 % B.p else 0

structure FibreProduct where
  algebra : Algebra
  coB : List (List Nat)
  coC : List (List Nat)

/-- ALG-015: the fibre product over the point, as the pushout of rings, with its universal-property witnesses
checked. -/
@[gaimua_req "GM-ALG-035" "GM-MTH-024"]
def fibreProduct (B C : Algebra) (pullbackOfRings : Bool) : R FibreProduct := do
  need (!pullbackOfRings) "F-SCH-PULLBACK-OF-RINGS"
    "the affine fibre product is the pushout of rings (the tensor product), not their pullback"
  inFragment B "structure-constants"
  inFragment C "structure-constants"
  need (B.p == C.p && B.n * C.n ≤ maxDim) "F-SCH-FRAGMENT-ESCAPE" "unsupported: the tensor exceeds the fragment"
  let T := tensor B C
  need (T.commutative && T.associative && T.unital) "F-SCH-FRAGMENT-ESCAPE" "internal: the tensor algebra failed its laws"
  need (isHom B T (coprojB B C) && isHom C T (coprojC B C)) "F-SCH-FRAGMENT-ESCAPE"
    "internal: a coprojection is not a homomorphism"
  pure ⟨T, coprojB B C, coprojC B C⟩

/-- The returned coprojections are checked unital homomorphisms into the returned algebra. -/
@[gaimua_req "GM-ALG-035" "GM-MTH-024"]
theorem fibreProduct_witnesses (B C : Algebra) (pb : Bool) (F : FibreProduct) (h : fibreProduct B C pb = .ok F) :
    isHom B F.algebra F.coB = true ∧ isHom C F.algebra F.coC = true := by
  unfold fibreProduct at h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨hh, h⟩ := need_bind_ok h
  cases h
  simpa [Bool.and_eq_true] using hh

/-! ## Nilpotents and the underlying space -/

def powV (A : Algebra) (x : List Nat) : Nat → List Nat
  | 0 => A.unit
  | k + 1 => A.mulV (powV A x k) x

/-- The basis vectors' images under the Frobenius iterate `x ↦ x^(p^m)` with `p^m ≥ dim`, which is additive in
characteristic `p`; its kernel is the nilradical. -/
def frobIterateRows (A : Algebra) : List (List Nat) :=
  let e := (List.range (A.n + 1)).foldl (fun acc _ => if acc ≥ A.n then acc else acc * A.p) 1
  (List.range A.n).map fun i => powV A (A.basis i) e

/-- The rank of a matrix over `𝔽_p`, by elimination (fuel: the number of rows). -/
def rankModP (p : Nat) (rows : List (List Nat)) (width : Nat) : Nat :=
  let inv (a : Nat) : Nat := (List.range (p - 2)).foldl (fun acc _ => (acc * a) % p) (1 % p)
  let reduce (pivots : List (List Nat × Nat)) (r : List Nat) : List Nat :=
    pivots.foldl (fun r (pr, col) =>
      let f := r.getD col 0
      if f == 0 then r else (List.range width).map fun t => (r.getD t 0 + (p - (f * pr.getD t 0) % p)) % p) r
  let pivots := rows.foldl (fun (ps : List (List Nat × Nat)) r =>
    let r' := reduce ps (r.map (· % p))
    match (List.range width).find? (fun t => r'.getD t 0 != 0) with
    | some col =>
      let c := inv (r'.getD col 0)
      ps ++ [(r'.map fun v => (v * c) % p, col)]
    | none => ps) []
  pivots.length

/-- `[GM-MTH-021]`: the dimension of the nilradical, listed in the loss column of the passage to the space. -/
@[gaimua_req "GM-MTH-021"]
def nilradicalDim (A : Algebra) : Nat := A.n - rankModP A.p (frobIterateRows A) A.n

/-! ## ALG-016: gluing -/

def stagesAll : List String := ["quotient", "glued-sheaf", "stalk-identification", "local-affineness"]

def cocycleOk (D : Descent.Datum) : R Unit :=
  match Descent.coherence D with
  | some (i, j, k, _) => .error ("F-SCH-COMPATIBLE-AS-GLUED", s!"the cocycle condition fails on ({i}, {j}, {k})")
  | none => .ok ()

def stagesResult (stages : List String) : R (String × List String) :=
  let missing := stagesAll.filter (!stages.contains ·)
  if missing.isEmpty then .ok ("GluedScheme", []) else .ok ("CandidateWithCocycleProof", missing)

/-- `[GM-SIT-001]`, `[GM-SIT-002]`: the triple-domain condition before the cocycle, then the four stages. -/
@[gaimua_req "GM-SIT-001" "GM-SIT-002" "GM-ALG-036"]
def glue (tripleDomain : Bool) (D : Descent.Datum) (stages : List String) : R (String × List String) :=
  need tripleDomain "F-SCH-COCYCLE-BEFORE-DOMAIN"
    "the transported triple-domain condition is discharged before the cocycle condition is checked" >>= fun _ =>
  Descent.formation D >>= fun _ => cocycleOk D >>= fun _ => stagesResult stages

/-- A glued object is returned only when all four effectivity stages are complete. -/
@[gaimua_req "GM-SIT-002"]
theorem glue_four_stages (t : Bool) (D : Descent.Datum) (st : List String) (rest : List String)
    (h : glue t D st = .ok ("GluedScheme", rest)) : ∀ x ∈ stagesAll, x ∈ st := by
  unfold glue at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  unfold stagesResult at h
  simp only at h
  split at h
  · rename_i hm
    intro x hx
    have := List.filter_eq_nil_iff.mp (List.isEmpty_iff.mp hm) x hx
    simpa using this
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact absurd h.1 (by decide)

/-! ## ALG-017: morphism properties as obligations -/

/-- The obligations a property claim incurs ([S01, Vol. V, §18.6, p. 12052]); the table is fixed. -/
def obligationsOf : String → Option (List String)
  | "finite" => some ["integral", "of-finite-type"]
  | "flat" => some ["flat-at-every-point"]
  | "unramified" => some ["locally-of-finite-type", "vanishing-relative-differentials"]
  | "etale" => some ["flat", "unramified", "locally-of-finite-presentation"]
  | "smooth" => some ["flat", "locally-of-finite-presentation", "smooth-fibres"]
  | "separated" => some ["diagonal-closed-immersion"]
  | "proper" => some ["separated", "of-finite-type", "universally-closed"]
  | _ => none

/-- `[GM-MTH-026]`, `[GM-ALG-037]`: the obligation graph of a property claim, every node open; no decision. -/
@[gaimua_req "GM-MTH-026" "GM-ALG-037"]
def obligationGraph (property : String) (requestDecision : Bool) : R (List String) :=
  if requestDecision then .error ("F-SCH-PROPERTY-DECIDED", s!"{property} is not decided in the fragment; its obligations are emitted")
  else match obligationsOf property with
    | some os => .ok os
    | none => .error ("F-SCH-FRAGMENT-ESCAPE", s!"unknown property {property}")

end GaiMua.Scheme
