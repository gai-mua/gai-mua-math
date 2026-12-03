module

public import GaiMua.Core.Math.Scheme

/-!
# Chapter 15 and Chapter 63: explicit bounded complexes over 𝔽_p

* **ALG-051** (`[GM-MTH-035]`, `[GM-ALG-075]`): an explicit bounded complex — modules `𝔽_p^{n_k}` in degrees
  `lo..hi` and differentials as matrices — is accepted only with `d_{k+1} ∘ d_k = 0` checked (`validate_sound`);
  its homology dimensions are computed exactly by elimination modulo `p`. An object known only to be bounded is
  refused as `unsupported`, with the required presentation named.
* **Coefficient worlds** (`[GM-MTH-086]`): every complex is bound to its world (the base field and its equality
  procedure); ranks, kernels or vanishing statements from two worlds are not compared without a change of world.
* **Truncation** (`[GM-MTH-038]`): a conclusion about a degree above the truncation of a simplicial object is
  refused.
-/

@[expose] public section

namespace GaiMua.Homological

open Finite

/-- A cochain complex over `𝔽_p` in degrees `lo, lo+1, …`: `dims k` is `n_{lo+k}`, `diffs k` the matrix of
`d : C^{lo+k} → C^{lo+k+1}` with `n_{lo+k+1}` rows and `n_{lo+k}` columns. -/
structure Complex where
  p : Nat
  lo : Int
  dims : List Nat
  diffs : List (List (List Nat))
  world : String

def mulM (p : Nat) (A B : List (List Nat)) (inner : Nat) : List (List Nat) :=
  A.map fun r => (List.range ((B.getD 0 []).length)).map fun j =>
    ((List.range inner).map fun k => r.getD k 0 * (B.getD k []).getD j 0).sum % p

def zeroM (A : List (List Nat)) : Bool := A.all (·.all (· == 0))

def shaped (C : Complex) : Bool :=
  C.diffs.length + 1 == C.dims.length &&
    (List.range C.diffs.length).all fun k =>
      let d := C.diffs.getD k []
      d.length == C.dims.getD (k + 1) 0 && d.all (·.length == C.dims.getD k 0)

def ddZero (C : Complex) : Bool :=
  (List.range (C.diffs.length - 1)).all fun k =>
    zeroM (mulM C.p (C.diffs.getD (k + 1) []) (C.diffs.getD k []) (C.dims.getD (k + 1) 0))

/-- ALG-051: the validation of an explicit bounded complex. -/
@[gaimua_req "GM-MTH-035" "GM-ALG-075"]
def validate (C : Complex) (presentation : String) : R Unit := do
  need (presentation == "explicit-bounded") "F-HOM-ABSTRACT-AS-EXPLICIT"
    "unsupported: the procedure requires an explicit bounded complex (modules and differential matrices)"
  need (Scheme.isPrime C.p && !C.world.isEmpty) "F-HOM-COEFFICIENT-WORLD"
    "the complex is bound to its coefficient world: a prime field and its equality procedure"
  need (shaped C) "F-HOM-COMPLEX-UNVERIFIED" "the differentials do not have the shapes of the modules"
  need (ddZero C) "F-HOM-COMPLEX-UNVERIFIED" "d ∘ d is not zero"

/-- An accepted complex has `d_{k+1} ∘ d_k = 0` in every degree. -/
@[gaimua_req "GM-MTH-035" "GM-ALG-075"]
theorem validate_sound (C : Complex) (pr : String) (h : validate C pr = .ok ()) : ddZero C = true := by
  unfold validate at h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  exact need_ok h

/-- The rank of the differential out of degree `lo + k`. -/
def rankOut (C : Complex) (k : Nat) : Nat :=
  if k < C.diffs.length then Scheme.rankModP C.p (C.diffs.getD k []) (C.dims.getD k 0) else 0

/-- `dim H^{lo+k} = n_k − rank d_k − rank d_{k−1}`. -/
def homologyDims (C : Complex) : List (Int × Nat) :=
  (List.range C.dims.length).map fun (k : Nat) =>
    (C.lo + (k : Int), C.dims.getD k 0 - rankOut C k - (if k = 0 then 0 else rankOut C (k - 1)))

/-- `[GM-MTH-086]`: two computed quantities are compared only within one coefficient world. -/
@[gaimua_req "GM-MTH-086"]
def compareWorlds (w1 w2 : String) (changeOfWorld : Bool) : R Unit :=
  need (w1 == w2 || changeOfWorld) "F-HOM-COEFFICIENT-WORLD"
    s!"a quantity of the world {w1} is not compared with one of {w2} without the change of world of Chapter 23"

/-- `[GM-MTH-038]`: a conclusion in degree `k` from an object truncated at `n` needs `k ≤ n`. -/
@[gaimua_req "GM-MTH-038"]
def withinTruncation (n k : Nat) : R Unit :=
  need (k ≤ n) "F-HOM-TRUNCATION-EXCEEDED" s!"a degree-{k} conclusion exceeds the truncation at dimension {n}"

@[gaimua_req "GM-MTH-038"]
theorem withinTruncation_ok (n k : Nat) (h : withinTruncation n k = .ok ()) : k ≤ n := by
  have := need_ok h
  simpa using this

end GaiMua.Homological
