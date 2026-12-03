module

public import GaiMua.Core.Math.Finite

/-!
# Chapters 14 and 60: finite fields, the quadratic extension, finite étale algebras and presented actions

**𝔽_p and 𝔽_p[t]/(t² − d).** Arithmetic modulo a declared `p`; an element of the quadratic extension is a pair
`(a, b)` read as `a + b t` with `t² = d`. Powers are iterated products, so `pow x e` is `x^e` by definition.
`noRoot` decides by exhaustion that `x² ≢ d` for every residue (`noRoot_sound`); this is the finite effective
fragment of the K2 event, computed and not estimated.

**ALG-027, the étale pilot** (`[GM-MTH-029]`, `[GM-ALG-049]`). A commutative unital 𝔽_p-algebra by structure
constants is étale in the executable profile when its trace pairing is nonsingular; nonsingularity is certified by
an inverse `N` with `T N = I` (mod p), which the engine finds and `checkEtale` checks (`checkEtale_sound`). Finite
dimension alone is never a ground (`F-ETC-FINITE-AS-ETALE`); finiteness and flatness alone are never étaleness
(`F-ETL-FLAT-AS-ETALE`): the unramified condition is the trace test, checked separately.

**ALG-029 and ALG-030** (`[GM-ALG-051]`, `[GM-ALG-052]`). A presented finite permutation action is validated
(group laws, action laws) and reported as the presented fragment it is; its finite quotient `G / ker` is extracted
with its generating data and `pi1_origin: unestablished`.
-/

@[expose] public section

namespace GaiMua.Galois

open Finite

/-! ## 𝔽_p and its quadratic extension -/

def addM (p a b : Nat) : Nat := (a + b) % p
def mulM (p a b : Nat) : Nat := (a * b) % p
def negM (p a : Nat) : Nat := (p - a % p) % p

/-- No residue squares to `d` modulo `p`. -/
def noRoot (p d : Nat) : Bool := (List.range p).all fun a => (a * a) % p != d % p

@[gaimua_req "GM-MTH-029"]
theorem noRoot_sound (p d : Nat) (h : noRoot p d = true) : ∀ a < p, (a * a) % p ≠ d % p := by
  intro a ha
  simp only [noRoot, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
  exact h a ha

/-- `a + b t` in `𝔽_p[t]/(t² − d)`. -/
structure Fp2 where
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

def Fp2.mul (p d : Nat) (x y : Fp2) : Fp2 :=
  ⟨(x.a * y.a + d * x.b * y.b) % p, (x.a * y.b + x.b * y.a) % p⟩

def Fp2.one : Fp2 := ⟨1, 0⟩

/-- `x^e`, as the iterated product. -/
def Fp2.pow (p d : Nat) (x : Fp2) (e : Nat) : Fp2 := (List.range e).foldl (fun acc _ => Fp2.mul p d acc x) Fp2.one

theorem Fp2.pow_succ (p d : Nat) (x : Fp2) (e : Nat) : Fp2.pow p d x (e + 1) = Fp2.mul p d (Fp2.pow p d x e) x := by
  simp [Fp2.pow, List.range_succ, List.foldl_append]

/-- The Frobenius `x ↦ x^p` on the extension. -/
def frob (p d : Nat) (x : Fp2) : Fp2 := Fp2.pow p d x p

/-- The checks of the K2 extension: `t² = d`, Frobenius fixes `1` and sends `t` to `−t`, and `t ≠ −t`. -/
def extensionChecks (p d : Nat) : List (String × Bool) :=
  [("t^2 = d", Fp2.mul p d ⟨0, 1⟩ ⟨0, 1⟩ == ⟨d % p, 0⟩),
   ("frobenius fixes 1", frob p d Fp2.one == Fp2.one),
   ("frobenius(t) = -t", frob p d ⟨0, 1⟩ == ⟨0, negM p 1⟩),
   ("frobenius(-t) = t", frob p d ⟨0, negM p 1⟩ == ⟨0, 1 % p⟩),
   ("t != -t", (⟨0, 1 % p⟩ : Fp2) != ⟨0, negM p 1⟩)]

/-- Every check passed means, in particular, that Frobenius exchanges the two roots `t` and `−t` of `x² − d`. -/
@[gaimua_req "GM-MTH-028"]
theorem extension_exchanges (p d : Nat) (h : (extensionChecks p d).all (·.2) = true) :
    frob p d ⟨0, 1⟩ = ⟨0, negM p 1⟩ ∧ frob p d ⟨0, negM p 1⟩ = ⟨0, 1 % p⟩ := by
  simp [extensionChecks] at h
  exact ⟨h.2.2.1, h.2.2.2.1⟩

/-! ## ALG-027: finite étale algebras by structure constants -/

/-- An algebra of dimension `n` over `𝔽_p`: `mult i j` is the coordinate vector of `eᵢ eⱼ`; `unit` of `1`. -/
structure Algebra where
  p : Nat
  n : Nat
  mult : List (List (List Nat))
  unit : List Nat

namespace Algebra

def c (A : Algebra) (i j : Nat) : List Nat := ((A.mult.getD i []).getD j []).map (· % A.p)
def vadd (A : Algebra) (u v : List Nat) : List Nat := (List.range A.n).map fun k => (u.getD k 0 + v.getD k 0) % A.p
def smulV (A : Algebra) (s : Nat) (u : List Nat) : List Nat := (List.range A.n).map fun k => (s * u.getD k 0) % A.p
def zero (A : Algebra) : List Nat := List.replicate A.n 0

/-- The structure constants reduced mod `p`, as arrays (indexed access in constant time). -/
def table (A : Algebra) : Array (Array (Array Nat)) :=
  (A.mult.map fun r => (r.map fun v => (v.map (· % A.p)).toArray).toArray).toArray

def entry (T : Array (Array (Array Nat))) (i j t : Nat) : Nat := ((T.getD i #[]).getD j #[]).getD t 0

/-- The product of two coordinate vectors, by bilinear extension of the structure constants:
`(u v)_t = Σᵢ Σⱼ uᵢ vⱼ c(i, j)_t` mod `p`. -/
def mulV (A : Algebra) (u v : List Nat) : List Nat :=
  let T := A.table
  let ua := u.toArray
  let va := v.toArray
  (List.range A.n).map fun t => ((List.range A.n).foldl (fun s i =>
    let ui := ua.getD i 0 % A.p
    if ui == 0 then s else (List.range A.n).foldl (fun s' j =>
      s' + ui * (va.getD j 0 % A.p) * entry T i j t) s) 0) % A.p

def basis (A : Algebra) (i : Nat) : List Nat := (List.range A.n).map fun k => if k == i then 1 else 0

def shaped (A : Algebra) : Bool :=
  A.p > 1 && A.n > 0 && A.mult.length == A.n && A.mult.all (fun r => r.length == A.n && r.all (·.length == A.n)) &&
    A.unit.length == A.n

def commutative (A : Algebra) : Bool := (List.range A.n).all fun i => (List.range A.n).all fun j => A.c i j == A.c j i

/-- Associativity on the basis: `(eᵢ eⱼ) eₖ = eᵢ (eⱼ eₖ)`, that is
`Σₘ c(i, j)ₘ c(m, k)_t = Σₘ c(j, k)ₘ c(i, m)_t` mod `p` for every `t`, decided on one table. -/
def associative (A : Algebra) : Bool :=
  let T := A.table
  let r := List.range A.n
  r.all fun i => r.all fun j => r.all fun k => r.all fun t =>
    (r.foldl (fun s m => s + entry T i j m * entry T m k t) 0) % A.p ==
      (r.foldl (fun s m => s + entry T j k m * entry T i m t) 0) % A.p

def unital (A : Algebra) : Bool := (List.range A.n).all fun i => A.mulV A.unit (A.basis i) == A.basis i

/-- The trace of multiplication by `x`: `Σₖ (x eₖ)ₖ`. -/
def trace (A : Algebra) (x : List Nat) : Nat :=
  ((List.range A.n).map fun k => (A.mulV x (A.basis k)).getD k 0).sum % A.p

def tracePairing (A : Algebra) : List (List Nat) :=
  (List.range A.n).map fun i => (List.range A.n).map fun j => A.trace (A.mulV (A.basis i) (A.basis j))

end Algebra

def matMulM (p : Nat) (M N : List (List Nat)) (n : Nat) : List (List Nat) :=
  M.map fun r => (List.range n).map fun j => ((List.range n).map fun k => r.getD k 0 * (N.getD k []).getD j 0).sum % p

def identityM (n : Nat) : List (List Nat) := (List.range n).map fun i => (List.range n).map fun j => if i == j then 1 else 0

/-- ALG-027 on the executable profile: the algebra laws, then the trace pairing with its inverse certificate. -/
@[gaimua_req "GM-MTH-029" "GM-ALG-049"]
def checkEtale (A : Algebra) (inverse : List (List Nat)) : R Unit := do
  need A.shaped "F-ETC-FINITE-AS-ETALE" "the structure constants are not a positive-dimensional table over F_p"
  need A.commutative "F-ETC-FINITE-AS-ETALE" "algebra-law counterexample: the multiplication is not commutative"
  need A.associative "F-ETC-FINITE-AS-ETALE" "algebra-law counterexample: the multiplication is not associative"
  need A.unital "F-ETC-FINITE-AS-ETALE" "algebra-law counterexample: the declared unit is not a unit"
  need (matMulM A.p A.tracePairing inverse A.n == identityM A.n) "F-ETL-FLAT-AS-ETALE"
    "the unramified condition fails: the trace pairing has no inverse modulo p, so the algebra is not étale"

/-- An accepted algebra is commutative, associative, unital, and its trace pairing has the checked inverse. -/
@[gaimua_req "GM-MTH-029" "GM-ALG-049"]
theorem checkEtale_sound (A : Algebra) (N : List (List Nat)) (h : checkEtale A N = .ok ()) :
    A.commutative = true ∧ A.associative = true ∧ A.unital = true ∧
      matMulM A.p A.tracePairing N A.n = identityM A.n := by
  unfold checkEtale at h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨h1, h⟩ := need_bind_ok h
  obtain ⟨h2, h⟩ := need_bind_ok h
  obtain ⟨h3, h⟩ := need_bind_ok h
  exact ⟨h1, h2, h3, by simpa using need_ok h⟩

/-! ## ALG-029 and ALG-030: a presented finite permutation action -/

/-- A finite group by its elements as permutations of `points` points (`perm g x` is the image of `x`) and its
multiplication table (`g * h` acts as `h` then `g`). -/
structure Action where
  points : Nat
  perms : List (List Nat)
  table : List (List Nat)
  identity : Nat

namespace Action

def size (G : Action) : Nat := G.perms.length
def act (G : Action) (g x : Nat) : Nat := (G.perms.getD g []).getD x x
def mul (G : Action) (g h : Nat) : Nat := (G.table.getD g []).getD h 0
def elems (G : Action) : List Nat := List.range G.size
def pts (G : Action) : List Nat := List.range G.points

def permutations (G : Action) : Bool := G.perms.all fun s =>
  s.length == G.points && s.all (· < G.points) && decide s.Nodup

def closed (G : Action) : Bool :=
  G.table.length == G.size && G.table.all (fun r => r.length == G.size && r.all (· < G.size))

def identityLaw (G : Action) : Bool := G.identity < G.size &&
  G.elems.all fun g => G.mul G.identity g == g && G.mul g G.identity == g

def inverses (G : Action) : Bool := G.elems.all fun g => G.elems.any fun h => G.mul g h == G.identity

def associativeLaw (G : Action) : Bool := G.elems.all fun a => G.elems.all fun b => G.elems.all fun c =>
  G.mul (G.mul a b) c == G.mul a (G.mul b c)

/-- The table is the composition of the permutations, and the identity acts trivially. -/
def actionLaw (G : Action) : Bool :=
  (G.pts.all fun x => G.act G.identity x == x) &&
  G.elems.all fun g => G.elems.all fun h => G.pts.all fun x => G.act (G.mul g h) x == G.act g (G.act h x)

def orbit (G : Action) (x : Nat) : List Nat := G.pts.filter fun y => G.elems.any fun g => G.act g x == y
def stabiliser (G : Action) (x : Nat) : List Nat := G.elems.filter fun g => G.act g x == x
def kernel (G : Action) : List Nat := G.elems.filter fun g => G.pts.all fun x => G.act g x == x

end Action

/-- ALG-029: the group and action laws of a presented action; the fragment is reported as such. -/
@[gaimua_req "GM-ALG-051"]
def checkAction (G : Action) : R Unit := do
  need (G.size > 0 && G.permutations) "F-ETC-FRAGMENT-AS-CATEGORY" "an element is not a permutation of the points"
  need G.closed "F-ETC-FRAGMENT-AS-CATEGORY" "group-law failure: the table is not closed"
  need G.identityLaw "F-ETC-FRAGMENT-AS-CATEGORY" "group-law failure: the identity is not two-sided"
  need G.inverses "F-ETC-FRAGMENT-AS-CATEGORY" "group-law failure: an element has no inverse"
  need G.associativeLaw "F-ETC-FRAGMENT-AS-CATEGORY" "group-law failure: the table is not associative"
  need G.actionLaw "F-ETC-FRAGMENT-AS-CATEGORY" "action-law failure: the table is not the composition of the permutations"

@[gaimua_req "GM-ALG-051"]
theorem checkAction_sound (G : Action) (h : checkAction G = .ok ()) :
    G.associativeLaw = true ∧ G.identityLaw = true ∧ G.inverses = true ∧ G.actionLaw = true := by
  unfold checkAction at h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨h1, h⟩ := need_bind_ok h
  obtain ⟨h2, h⟩ := need_bind_ok h
  obtain ⟨h3, h⟩ := need_bind_ok h
  exact ⟨h3, h1, h2, need_ok h⟩

/-- Elements of the kernel act trivially on every point. -/
@[gaimua_req "GM-ALG-052"]
theorem kernel_trivial (G : Action) : ∀ g ∈ G.kernel, ∀ x ∈ G.pts, G.act g x = x := by
  intro g hg x hx
  simp only [Action.kernel, List.mem_filter, List.all_eq_true, beq_iff_eq] at hg
  exact hg.2 x hx

/-- The cosets of the kernel: the finite image `G / ker` of the action, as classes of elements. -/
def quotientClasses (G : Action) : List (List Nat) :=
  (G.elems.map fun g => (G.elems.filter fun h => G.pts.all fun x => G.act g x == G.act h x)).eraseDups

end GaiMua.Galois
