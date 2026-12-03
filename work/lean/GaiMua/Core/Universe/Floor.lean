module

public import GaiMua.Core.Universe.Boundary
public import GaiMua.Core.Kernel.LinAlg

/-!
# Chapter 40: GCL, the semantic floor

* **Reduction and claims** (`[GM-MUE-017]`, `[GM-MUE-018]`). A substrate value is admitted only with a floor
  presentation of a registered kind; a claim is admitted only about a presented subject (`admitValue_sound`,
  `claim_sound`).
* **Registered kinds** (`[GM-MUE-019]`). The six kinds of §40.2 are the kinds of the founding epoch; a presentation
  of another kind is a presentation refusal, and the set is extended only by a successor epoch (`extend_sound`).
* **Carriers** (`[GM-MUE-038]`). A carrier names its kind, its coefficients and its size with the sealed scope that
  imposes it; a finite-dimensional carrier is never read as a finite set; and when two composites differ the
  difference is retained exactly (`retain_sound`).
* **Comparisons** (`[GM-MUE-020]`). Two presentations are one object only through a verified comparison; until then
  the identification is an open obligation (`answer_sound`). The comparison verified here is between the two
  presentations of a finite algebra over `𝔽_p` the worked example uses: `𝔽_p[x]/(f)` by generator and relation, and
  an algebra by structure constants on a basis. The map `x ↦ y` is checked to be an isomorphism at the floor: the
  table is a commutative, associative, unital algebra (checked on the basis), `f(y) = 0`, and `1, y, …, y^{d−1}` have
  rank `d = dim B` over `𝔽_p`, so the induced algebra map is bijective.
* **Refusals** (`[GM-MUE-021]`). A question is decided, or refused as a presentation, effectivity or bound refusal,
  each with its own code naming its cause (`ask_kinds`); a report that names a different refusal than the one
  returned is rejected.
-/

@[expose] public section

namespace GaiMua.Universe.Floor

open Check Identity Universe

/-! ## §40.2 Registered kinds and the questions decidable at the floor -/

/-- The presentation kinds of the founding epoch, with the questions decidable for each (§40.2). -/
def founding : List (String × List String) :=
  [("finitely-presented-algebra", ["ideal-equality", "membership", "localisation"]),
   ("finite-module", ["equality", "kernel", "image", "quotient"]),
   ("bounded-complex", ["cohomology", "quasi-isomorphism", "cone"]),
   ("finite-diagram", ["commutativity", "limit", "colimit"]),
   ("finite-set", ["equality", "image", "fibre"]),
   ("finite-group", ["order", "subgroups", "conjugacy-classes", "automorphisms"])]

/-- The founding contract epoch, under which the six kinds are registered. -/
def foundingEpoch : String := "GAI-MUA-2026-08-07"

/-- The kinds registered per epoch. -/
abbrev Registry := List (String × List (String × List String))

def kindsOf (reg : Registry) (epoch : String) : List (String × List String) := (reg.lookup epoch).getD []

/-- `FloorPresentation` (§40.5), with the size of its datum. -/
structure Presentation where
  kind : String
  base : String
  size : Nat
  normalForm : String
  verified : List String
  epoch : String
  deriving DecidableEq, Repr

/-- A base is `ℤ`, a prime field `𝔽_p`, or a presented algebra over one. -/
def isPrime (p : Nat) : Bool := p ≥ 2 && (List.range p).all fun i => i < 2 || i * i > p || p % i != 0

/-- The value of a nonempty list of decimal digits. -/
def digitsVal : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc => if c.isDigit then digitsVal cs (10 * acc + (c.toNat - '0'.toNat)) else none

def baseOk (b : String) : Bool :=
  b == "Z" || b.startsWith "algebra-over:" ||
    match b.toList with
    | 'F' :: '_' :: d :: ds => (digitsVal (d :: ds) 0).any isPrime
    | _ => false

@[gaimua_req "GM-MUE-019"]
def checkPresentation (reg : Registry) (p : Presentation) : J Unit := do
  req ((kindsOf reg p.epoch).any (·.1 == p.kind)) "F-GCL-KIND-UNREGISTERED" "kind"
    s!"{p.kind} is not a presentation kind registered for epoch {p.epoch}"
  req (baseOk p.base && !p.normalForm.isEmpty && !p.verified.isEmpty) "F-GCL-KIND-UNREGISTERED" "base"
    "a floor presentation names its base, its normal form and the checks performed on admission"

/-- An admitted presentation is of a kind registered for its epoch. -/
@[gaimua_req "GM-MUE-019"]
theorem checkPresentation_sound (reg : Registry) (p : Presentation) (h : checkPresentation reg p = .ok ()) :
    ∃ qs, (p.kind, qs) ∈ kindsOf reg p.epoch := by
  unfold checkPresentation at h
  obtain ⟨⟨k, qs⟩, hm, hk⟩ := List.any_eq_true.mp (req_bind_ok h).1
  have : k = p.kind := by simpa using hk
  exact ⟨qs, this ▸ hm⟩

/-- The admitted set is extended only by registering a successor epoch that keeps the predecessor's kinds. -/
@[gaimua_req "GM-MUE-019"]
def extend (reg : Registry) (epoch successor : String) (added : List (String × List String)) : J Registry := do
  req (!successor.isEmpty && (reg.lookup successor).isNone) "F-GCL-KIND-EXTENDED" "epoch_id"
    s!"the admitted kinds of {epoch} are extended only by a successor epoch"
  req ((reg.lookup epoch).isSome) "F-GCL-KIND-EXTENDED" "epoch_id" s!"{epoch} is not registered"
  .ok ((successor, kindsOf reg epoch ++ added) :: reg)

/-- An extension leaves every registered epoch's kinds unchanged and adds a new epoch. -/
@[gaimua_req "GM-MUE-019"]
theorem extend_sound (reg : Registry) (e s : String) (a : List (String × List String)) (r : Registry)
    (h : extend reg e s a = .ok r) : (reg.lookup s).isNone ∧ r = (s, kindsOf reg e ++ a) :: reg := by
  unfold extend at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨_, h⟩ := req_bind_ok h
  simp only [Bool.and_eq_true] at h1
  exact ⟨h1.2, by cases h; rfl⟩

/-! ## §40.1 Reduction and claims -/

@[gaimua_req "GM-MUE-017"]
def admitValue (reg : Registry) (reduction : Option Presentation) : J Unit :=
  match reduction with
  | none => refuse "F-GCL-UNREDUCED" "reduction" "a substrate value is admitted only with a floor-level presentation"
  | some p => checkPresentation reg p

@[gaimua_req "GM-MUE-017"]
theorem admitValue_sound (reg : Registry) (r : Option Presentation) (h : admitValue reg r = .ok ()) :
    ∃ p, r = some p ∧ checkPresentation reg p = .ok () := by
  cases r with
  | none => simp [admitValue, refuse] at h
  | some p => exact ⟨p, rfl, h⟩

/-- The subject of a claim: a presentation, or only a name. -/
inductive Subject where
  | presented (p : Presentation)
  | named (name : String)
  deriving DecidableEq, Repr

@[gaimua_req "GM-MUE-018"]
def claim (reg : Registry) : Subject → J Unit
  | .presented p => checkPresentation reg p
  | .named n => refuse "F-GCL-CLAIM-UNPRESENTED" "subject" s!"{n} is named but not presented at the floor"

@[gaimua_req "GM-MUE-018"]
theorem claim_sound (reg : Registry) (s : Subject) (h : claim reg s = .ok ()) :
    ∃ p, s = .presented p ∧ checkPresentation reg p = .ok () := by
  cases s with
  | presented p => exact ⟨p, rfl, h⟩
  | named n => simp [claim, refuse] at h

/-! ## §40.4 The three refusals -/

inductive RefusalKind where
  | presentation | effectivity | bound
  deriving DecidableEq, Repr

def RefusalKind.code : RefusalKind → String
  | .presentation => "F-GCL-KIND-UNREGISTERED" | .effectivity => "F-GCL-EFFECTIVITY" | .bound => "F-GCL-BOUND"

def RefusalKind.ofCode? (c : String) : Option RefusalKind :=
  [RefusalKind.presentation, .effectivity, .bound].find? (·.code == c)

/-- Ask a question of a presentation: refused as a presentation refusal when the kind is not registered, as an
effectivity refusal when the question is not decidable at the floor for the kind, and as a bound refusal when the
datum exceeds the envelope; otherwise the question is decided. -/
@[gaimua_req "GM-MUE-021"]
def ask (reg : Registry) (envelope : Nat) (p : Presentation) (question : String) : J Unit :=
  match (kindsOf reg p.epoch).lookup p.kind with
  | none => refuse (RefusalKind.presentation.code) "kind" s!"{p.kind} is not a registered presentation kind"
  | some qs =>
    if !qs.contains question then
      refuse (RefusalKind.effectivity.code) "question" s!"{question} is not decidable at the floor for {p.kind}"
    else if p.size > envelope then
      refuse (RefusalKind.bound.code) "envelope" s!"{question} exceeds the declared envelope {envelope}"
    else .ok ()

/-- Every refusal of `ask` is one of the three kinds, by its own code; the three codes are distinct. -/
@[gaimua_req "GM-MUE-021"]
theorem ask_kinds (reg : Registry) (n : Nat) (p : Presentation) (q : String) (r : Refusal) (h : ask reg n p q = .error r) :
    ∃ k : RefusalKind, r.code = k.code := by
  unfold ask at h
  split at h
  · exact ⟨.presentation, by simp [refuse] at h; rw [← h]⟩
  · split at h
    · exact ⟨.effectivity, by simp [refuse] at h; rw [← h]⟩
    · split at h
      · exact ⟨.bound, by simp [refuse] at h; rw [← h]⟩
      · cases h

@[gaimua_req "GM-MUE-021"]
theorem RefusalKind.code_injective (a b : RefusalKind) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> simp_all [RefusalKind.code]

/-- A report of a refusal names the refusal that was returned. -/
@[gaimua_req "GM-MUE-021"]
def checkReport (returned reported : String) : J Unit :=
  req (returned == reported && (RefusalKind.ofCode? reported).isSome) "F-GCL-REFUSAL-MISREPORTED" "refusal"
    s!"{returned} is reported as {reported}"

/-! ## §40.2 Carriers -/

/-- The size of a carrier, with the sealed scope that imposes it. -/
inductive Size where
  | finiteSet (n : Nat) (scope : String)
  | finiteDimensional (d : Nat) (scope : String)
  | unbounded
  deriving DecidableEq, Repr

def Size.scope : Size → String
  | .finiteSet _ s | .finiteDimensional _ s => s
  | .unbounded => "unbounded"

structure Carrier where
  kind : String
  coefficients : String
  size : Option Size
  deriving DecidableEq, Repr

@[gaimua_req "GM-MUE-038"]
def checkCarrier (c : Carrier) : J Unit := do
  req (!c.kind.isEmpty && !c.coefficients.isEmpty) "F-GCL-CARRIER-UNTYPED" "carrier"
    "a carrier is typed with its kind and coefficients"
  match c.size with
  | none => refuse "F-GCL-CARRIER-UNTYPED" "size" "a carrier is typed with its size as imposed by a sealed scope"
  | some s => req (!s.scope.isEmpty) "F-GCL-CARRIER-UNTYPED" "size" "a size names the sealed scope imposing it"

/-- A carrier is read as a finite set only when its size is a finite underlying set; finite-dimensional never is. -/
@[gaimua_req "GM-MUE-038"]
def asFiniteSet (c : Carrier) : J Nat :=
  match c.size with
  | some (.finiteSet n _) => .ok n
  | _ => refuse "F-GCL-CARRIER-UNTYPED" "size" "finite-dimensional never means a finite underlying set"

@[gaimua_req "GM-MUE-038"]
theorem asFiniteSet_sound (c : Carrier) (n : Nat) (h : asFiniteSet c = .ok n) : ∃ s, c.size = some (.finiteSet n s) := by
  unfold asFiniteSet at h
  split at h
  · cases h; exact ⟨_, by assumption⟩
  · simp [refuse] at h

/-- The entrywise difference of two matrices. -/
def msub (l r : LinAlg.Mat) : LinAlg.Mat := List.zipWith LinAlg.vsub l r

/-- When two composites differ, the record retains their difference, exactly, in its carrier. -/
@[gaimua_req "GM-MUE-038"]
def retainDifference (l r : LinAlg.Mat) (recorded : Option LinAlg.Mat) : J Unit :=
  if l == r then .ok ()
  else req (recorded == some (msub l r)) "F-GCL-CARRIER-UNTYPED" "difference"
    "the difference of two composites is retained in its carrier"

@[gaimua_req "GM-MUE-038"]
theorem retain_sound (l r : LinAlg.Mat) (d : Option LinAlg.Mat) (h : retainDifference l r d = .ok ()) (hne : l ≠ r) :
    d = some (msub l r) := by
  unfold retainDifference at h
  have : (l == r) = false := by simpa using hne
  rw [this] at h
  simpa using req_ok h

/-! ## §40.3 Finite algebras over 𝔽_p and their comparison -/

/-- `r · x^k mod p` by repeated squaring, with fuel for the bits of `k`. -/
def powModAux (p : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, r => r
  | fuel + 1, x, k, r =>
    if k == 0 then r else powModAux p fuel (x * x % p) (k / 2) (if k % 2 == 1 then r * x % p else r)

def powMod (b e p : Nat) : Nat := powModAux p 64 (b % p) e (1 % p)

def inv (a p : Nat) : Nat := powMod a (p - 2) p

/-- The rank over `𝔽_p` of a list of rows, by elimination. -/
def rankMod (p : Nat) : Nat → List (List Nat) → Nat
  | 0, _ => 0
  | fuel + 1, rows =>
    match rows.find? (fun r => r.any (· % p != 0)) with
    | none => 0
    | some r =>
      let c := (r.findIdx? (· % p != 0)).getD 0
      let piv := r.map (· * inv (r.getD c 0 % p) p % p)
      let rest := (rows.erase r).map fun s =>
        let f := s.getD c 0 % p
        (s.zip piv).map fun (x, y) => (x % p + (p - f) * y % p) % p
      1 + rankMod p fuel rest

/-- An algebra over `𝔽_p` by structure constants: `table[i][j]` is the coordinate vector of `eᵢ eⱼ`. -/
structure TableAlgebra where
  p : Nat
  n : Nat
  one : List Nat
  table : List (List (List Nat))
  deriving DecidableEq, Repr

namespace TableAlgebra

def zero (B : TableAlgebra) : List Nat := List.replicate B.n 0
def basis (B : TableAlgebra) (i : Nat) : List Nat := (List.range B.n).map fun k => if k == i then 1 else 0
def add (B : TableAlgebra) (u v : List Nat) : List Nat := (u.zip v).map fun (a, b) => (a + b) % B.p
def scale (B : TableAlgebra) (c : Nat) (v : List Nat) : List Nat := v.map (c * · % B.p)
def entry (B : TableAlgebra) (i j : Nat) : List Nat := (B.table.getD i []).getD j B.zero

def mul (B : TableAlgebra) (u v : List Nat) : List Nat :=
  (List.range B.n).foldl (fun acc i => (List.range B.n).foldl (fun acc j =>
    B.add acc (B.scale (u.getD i 0 * v.getD j 0) (B.entry i j))) acc) B.zero

def vecOk (B : TableAlgebra) (v : List Nat) : Bool := v.length == B.n && v.all (· < B.p)

/-- Well formed, and a commutative, associative, unital algebra, checked on the basis. -/
def lawful (B : TableAlgebra) : Bool :=
  let idx := List.range B.n
  isPrime B.p && B.n ≥ 1 && B.vecOk B.one && B.table.length == B.n &&
    B.table.all (fun row => row.length == B.n && row.all B.vecOk) &&
    idx.all (fun i => B.mul B.one (B.basis i) == B.basis i) &&
    idx.all (fun i => idx.all fun j => B.entry i j == B.entry j i) &&
    idx.all (fun i => idx.all fun j => idx.all fun k =>
      B.mul (B.mul (B.basis i) (B.basis j)) (B.basis k) == B.mul (B.basis i) (B.mul (B.basis j) (B.basis k)))

/-- `f(y)` for `f` given by its coefficients from degree 0 upward, by Horner's rule. -/
def eval (B : TableAlgebra) (f : List Nat) (y : List Nat) : List Nat :=
  f.reverse.foldl (fun acc c => B.add (B.mul acc y) (B.scale c B.one)) B.zero

def powers (B : TableAlgebra) (y : List Nat) : Nat → List (List Nat)
  | 0 => []
  | k + 1 => (B.powers y k) ++ [((List.range k).foldl (fun acc _ => B.mul acc y) B.one)]

end TableAlgebra

/-- `𝔽_p[x]/(f)`, `f` monic of degree at least one, coefficients from degree 0 upward. -/
structure QuotientAlgebra where
  p : Nat
  f : List Nat
  deriving DecidableEq, Repr

def QuotientAlgebra.degree (A : QuotientAlgebra) : Nat := A.f.length - 1

def QuotientAlgebra.lawful (A : QuotientAlgebra) : Bool :=
  isPrime A.p && A.f.length ≥ 2 && A.f.getLast? == some 1 && A.f.all (· < A.p)

/-- The strength a verified comparison records (`PresentationComparison.strength`). -/
inductive Strength where
  | equality | isomorphism | bijection | comparable
  deriving DecidableEq, Repr

def Strength.tag : Strength → String
  | .equality => "Equality" | .isomorphism => "Isomorphism" | .bijection => "Bijection" | .comparable => "Comparable"

/-- The comparison `x ↦ y` from `𝔽_p[x]/(f)` to a table algebra, verified at the floor. -/
@[gaimua_req "GM-MUE-020"]
def verifyComparison (A : QuotientAlgebra) (B : TableAlgebra) (y : List Nat) : J Strength := do
  req (A.lawful && B.lawful && A.p == B.p) "F-GCL-COMPARISON-ASSUMED" "presentations"
    "both presentations are lawful finite algebras over the same prime field"
  req (B.vecOk y) "F-GCL-COMPARISON-ASSUMED" "comparison" "the image of the generator is an element of the target"
  req (B.eval A.f y == B.zero) "F-GCL-COMPARISON-ASSUMED" "comparison" "f(y) ≠ 0: the map is not an algebra map"
  req (A.degree == B.n && rankMod B.p (B.n + 1) (B.powers y A.degree) == B.n) "F-GCL-COMPARISON-ASSUMED" "comparison"
    "1, y, …, y^(d−1) are not a basis of the target: the map is not bijective"
  .ok .isomorphism

/-- A verified comparison records `Isomorphism` only after checking the algebra laws of the target, `f(y) = 0`,
and that the powers of `y` below the degree span the target with the right dimension. -/
@[gaimua_req "GM-MUE-020"]
theorem verifyComparison_sound (A : QuotientAlgebra) (B : TableAlgebra) (y : List Nat) (s : Strength)
    (h : verifyComparison A B y = .ok s) :
    s = .isomorphism ∧ B.lawful = true ∧ A.lawful = true ∧ B.eval A.f y = B.zero ∧ A.degree = B.n ∧
      rankMod B.p (B.n + 1) (B.powers y A.degree) = B.n := by
  unfold verifyComparison at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨_, h⟩ := req_bind_ok h
  obtain ⟨h3, h⟩ := req_bind_ok h
  obtain ⟨h4, h⟩ := req_bind_ok h
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h3 h4
  cases h
  exact ⟨rfl, h1.1.2, h1.1.1, h3, h4.1, h4.2⟩

/-- A question posed about one presentation is answered on another only through a verified comparison between
them; otherwise the identification is an open obligation. -/
@[gaimua_req "GM-MUE-020"]
def answerFor (asked computedOn : String) (verified : List (String × String)) : J Unit :=
  req (asked == computedOn || verified.contains (asked, computedOn) || verified.contains (computedOn, asked))
    "F-GCL-COMPARISON-ASSUMED" "comparison"
    s!"{asked} and {computedOn} are two objects until a comparison is supplied and verified (open obligation)"

@[gaimua_req "GM-MUE-020"]
theorem answer_sound (a c : String) (v : List (String × String)) (h : answerFor a c v = .ok ()) :
    a = c ∨ (a, c) ∈ v ∨ (c, a) ∈ v := by
  have := req_ok h
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at this
  rcases this with (h | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- Membership of `g` in `(f)` in `𝔽_p[x]`: the remainder of `g` by the monic `f` is zero. -/
def remainder (p : Nat) (f : List Nat) : Nat → List Nat → List Nat
  | 0, g => g
  | fuel + 1, g =>
    let g := (g.reverse.dropWhile (· % p == 0)).reverse
    if g.length < f.length then g
    else
      let lead := g.getLast?.getD 0 % p
      let shift := g.length - f.length
      let sub := (List.replicate shift 0 ++ f.map (· * lead % p))
      remainder p f fuel ((g.zip sub).map fun (a, b) => (a % p + (p - b % p)) % p)

def QuotientAlgebra.isZero (A : QuotientAlgebra) (g : List Nat) : Bool :=
  (remainder A.p A.f (g.length + 1) g).all (· % A.p == 0)

namespace Example

/-- §40.7 with its base read as `𝔽₂`: `𝔽₂[x]/(x² + x + 1)`, and `𝔽₄` by its table on the basis `(1, ω)`,
`ω² = 1 + ω`. -/
def A : QuotientAlgebra := ⟨2, [1, 1, 1]⟩
def B : TableAlgebra := ⟨2, 2, [1, 0], [[[1, 0], [0, 1]], [[0, 1], [1, 1]]]⟩

/-- The comparison `x ↦ ω` is verified at strength `Isomorphism`. -/
@[gaimua_req "GM-MUE-020"]
theorem example_comparison : (verifyComparison A B [0, 1]).toOption = some .isomorphism := by decide +kernel

/-- `x ↦ 1` is not an algebra map, and `x ↦ 0` is not either: neither is a root of `x² + x + 1`. -/
@[gaimua_req "GM-MUE-020"]
theorem example_refused : (verifyComparison A B [1, 0]).toOption = none ∧ (verifyComparison A B [0, 0]).toOption = none := by
  decide +kernel

/-- Membership is decided on the normal form: `x² + x + 1 ∈ (f)`, `x ∉ (f)`. -/
theorem example_membership : A.isZero [1, 1, 1] = true ∧ A.isZero [0, 1] = false ∧ A.isZero [1, 0, 1, 1] = false := by
  decide +kernel

end Example

end GaiMua.Universe.Floor
