module

public import GaiMua.Core.Universe.Boundary

/-!
# Chapters 29–33: caches and levels of the context tower, the two ledgers, stalk instruments, sieves, the schedule
loader and the conformal threshold

* **Context tower** (`[GM-TOP-012]`, `[GM-TOP-015]`, `[GM-TOP-016]`). Sufficiency is a function of the cover and is
  recomputed after a refinement (`sufficiency`, `querySufficiency`); a cover cache keys on the transition that produced
  the record (`CoverCache`, `cache_by_transition`); level identity is decided by the tilted structure
  (`identifyLevels`).
* **Ledgers** (`[GM-TOP-064]`). A norm certificate and an annihilator certificate compose by their own laws — norms by an
  amplified sum, annihilators by a product of ideals whose order adds (`compose`, `compose_same_ledger`).
* **Stalk instruments** (`[GM-TOP-080]`). A stalk-level instrument is graded as a local measurement and no gluing verdict
  is routed through one (`readInstrument`).
* **Sieves** (`[GM-TOP-100]`). The support sieve is the required field; propositions are compared by inclusion of
  sieves (`compare`), the fraction is a derived summary, and a fraction-ordered ranking of incomparable supports is
  refused (`rank`); the incomparability count is exported (`Example` of §33.12).
* **Schedule loader** (`[GM-TOP-108]`). Each entry is checked when the manifest is loaded, before any input: it parses,
  stays in the geometric fragment and names declared atoms only; the loader halts at the first inadmissible entry,
  naming it and the clause (`load`, `load_sound`).
* **Conformal threshold** (`[GM-TOP-111]`). Split-conformal: the threshold is the `⌈(n+1)(1−α)⌉`-th smallest calibration
  score, reported with its level and the direction it bounds; the sentinel where that rank exceeds `n` (`conformal`,
  `conformal_sentinel_iff`).
-/

@[expose] public section

namespace GaiMua.Kernel.Readouts

open Check Identity Universe

/-! ## The context tower -/

/-- A cover: its patches over atoms. -/
abbrev Cover := List (List Nat)

/-- Sufficiency of a cover for a region: every atom of the region is in a patch. -/
def sufficiency (c : Cover) (region : List Nat) : Bool := region.all fun a => c.any (·.contains a)

/-- `[GM-TOP-012]`: a verdict cached for one cover answers only for that cover; after a refinement it is recomputed. -/
@[gaimua_req "GM-TOP-012"]
def querySufficiency (cachedFor : Cover) (cached : Bool) (current : Cover) (region : List Nat) (useCache : Bool) :
    J Bool :=
  if cachedFor == current then .ok cached
  else if useCache then refuse "F-CTX-SUFFICIENCY-CACHED" "cache" "the cover was refined; sufficiency is recomputed"
  else .ok (sufficiency current region)

@[gaimua_req "GM-TOP-012"]
theorem querySufficiency_refined {c c' : Cover} {v : Bool} {r : List Nat} {u : Bool} {b : Bool} (hne : c ≠ c')
    (h : querySufficiency c v c' r u = .ok b) : b = sufficiency c' r := by
  unfold querySufficiency at h
  have hb : (c == c') = false := by simpa using hne
  simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · simp [refuse] at h
  · cases h; rfl

/-- A record of the cover cache. -/
structure CoverRecord where
  transition : String
  cover : Cover
  nerve : List (Nat × Nat)
  buffer : List Int
  deriving DecidableEq, Repr

/-- The cover cache keyed on the transition that produced each record. -/
abbrev CoverCache := List (String × CoverRecord)

def CoverCache.put (c : CoverCache) (r : CoverRecord) : CoverCache :=
  if c.any (·.1 == r.transition) then c else c ++ [(r.transition, r)]

@[gaimua_req "GM-TOP-015"]
theorem cache_by_transition (r₁ r₂ : CoverRecord) (h : r₁.transition ≠ r₂.transition) :
    ((CoverCache.put (CoverCache.put [] r₁) r₂).length) = 2 := by
  simp [CoverCache.put, h]

/-- `[GM-TOP-015]`. -/
@[gaimua_req "GM-TOP-015"]
def cacheKey (key : String) : J Unit :=
  req (key == "transition") "F-CTX-CACHE-BY-COVER" "key"
    s!"a cover cache keys on the transition that produced the record, not on the {key}"

/-- A level of a context tower: its tilted structure and its value buffer. -/
structure Level where
  tilted : List (Nat × Nat)
  buffer : List Int
  deriving DecidableEq, Repr

/-- `[GM-TOP-016]`. -/
@[gaimua_req "GM-TOP-016"]
def identifyLevels (a b : Level) (basis : String) : J Bool := do
  req (basis == "tilted_structure") "F-CTX-LEVEL-BY-VALUES" "basis"
    "level identity is decided by the tilted structure, not by the value buffers"
  pure (a.tilted == b.tilted)

/-! ## The two ledgers -/

inductive Cert where
  /-- A norm bound and the amplification of its law. -/
  | norm (bound : Nat) (amplification : Nat)
  /-- An annihilator: the power of the ideal that annihilates. -/
  | annihilator (order : Nat)
  deriving DecidableEq, Repr

def Cert.ledger : Cert → String
  | .norm .. => "norm"
  | .annihilator _ => "annihilator"

/-- `[GM-TOP-064]`: each ledger composes by its own law. -/
@[gaimua_req "GM-TOP-064"]
def compose (law : String) : Cert → Cert → J Cert
  | .norm a k, .norm b k' =>
    if law == "amplified_sum" then .ok (.norm (max k k' * (a + b)) (max k k'))
    else refuse "F-NUC-NORM-AS-ANNIHILATOR" "law" s!"norm certificates compose by the amplified sum, not by the {law} law"
  | .annihilator a, .annihilator b =>
    if law == "ideal_product" then .ok (.annihilator (a + b))
    else refuse "F-NUC-NORM-AS-ANNIHILATOR" "law" s!"annihilator certificates compose by the ideal product, not by the {law} law"
  | _, _ => refuse "F-NUC-NORM-AS-ANNIHILATOR" "ledger" "a norm certificate is not an annihilator certificate"

@[gaimua_req "GM-TOP-064"]
theorem compose_same_ledger {l : String} {a b c : Cert} (h : compose l a b = .ok c) :
    a.ledger = b.ledger ∧ c.ledger = a.ledger := by
  cases a <;> cases b <;> simp only [compose] at h <;> (try split at h) <;> (try simp [refuse] at h) <;>
    (try (cases h; simp [Cert.ledger]))

/-! ## Stalk instruments -/

inductive Grade where
  | local_ | global
  deriving DecidableEq, Repr

def gradeOf : String → Grade
  | "stalk" => .local_
  | _ => .global

/-- `[GM-TOP-080]`: a stalk-level instrument is a local measurement; it carries no gluing verdict. -/
@[gaimua_req "GM-TOP-080"]
def readInstrument (kind verdict : String) : J Grade := do
  req (!(gradeOf kind == .local_ && verdict == "gluing")) "F-OBS-STALK-VERDICT" "verdict"
    "a stalk-level instrument is graded as a local measurement; isomorphic stalks do not decide gluing"
  pure (gradeOf kind)

/-! ## Sieves -/

/-- A tracked proposition and its support sieve (a down-set of contexts, as a list). -/
structure Prop' where
  name : String
  sieve : List Nat
  deriving DecidableEq, Repr

def subset (a b : List Nat) : Bool := a.all b.contains

inductive Cmp where
  | below | above | equal | incomparable
  deriving DecidableEq, Repr

/-- Comparison by inclusion of sieves. -/
def compare (p q : Prop') : Cmp :=
  match subset p.sieve q.sieve, subset q.sieve p.sieve with
  | true, true => .equal
  | true, false => .below
  | false, true => .above
  | false, false => .incomparable

def incomparablePairs (ps : List Prop') : Nat :=
  (ps.zipIdx.flatMap fun (p, i) => ps.zipIdx.filterMap fun (q, j) =>
    if i < j && compare p q == .incomparable then some () else none).length

/-- `[GM-TOP-100]`: a ranking is the inclusion order; a fraction order over incomparable supports is refused. -/
@[gaimua_req "GM-TOP-100"]
def rank (ps : List Prop') (by_ : String) : J Nat := do
  req (by_ == "inclusion" || incomparablePairs ps == 0) "F-LOG-FRACTION-ORDER" "order"
    s!"{incomparablePairs ps} pairs have incomparable supports; ordering them by fraction invents a total order"
  pure (incomparablePairs ps)

namespace Example

/-- §33.12: six atoms; three propositions forced on half the sub-contexts each, with pairwise incomparable sieves. -/
def props : List Prop' := [⟨"independent sources", [0, 1, 2]⟩, ⟨"paraphrases", [2, 3, 4]⟩, ⟨"mixed", [4, 5, 0]⟩]

example : incomparablePairs props = 3 := by decide
example : (rank props "fraction").isOk = false := by decide
example : (rank props "inclusion").toOption = some 3 := by decide

end Example

/-! ## The schedule loader -/

structure Entry where
  id : String
  parsed : Bool
  connectives : List String
  atoms : List String
  deriving DecidableEq, Repr

def geometric : List String := ["and", "or", "exists", "true", "false"]

/-- The violated clause of an entry, or none. -/
def violation (declared : List String) (e : Entry) : Option String :=
  if !e.parsed then some "the entry parses in the concrete typed syntax"
  else match e.connectives.find? (!geometric.contains ·) with
    | some c => some s!"the entry stays in the geometric fragment ({c} is not geometric)"
    | none => match e.atoms.find? (!declared.contains ·) with
      | some a => some s!"atomic predicates range over the declared atoms ({a} is not declared)"
      | none => none

/-- `[GM-TOP-108]`: the loader halts at the first inadmissible entry, before any input is seen. -/
@[gaimua_req "GM-TOP-108"]
def load (declared : List String) (entries : List Entry) : J (List String) :=
  match entries.findSome? fun e => (violation declared e).map (e.id, ·) with
  | some (i, c) => refuse "F-LOG-SCHEDULE-ADMITTED" i s!"the loader halts at entry {i}: {c}"
  | none => .ok (entries.map (·.id))

@[gaimua_req "GM-TOP-108"]
theorem load_sound {d : List String} {es : List Entry} {ids : List String} (h : load d es = .ok ids) :
    ∀ e ∈ es, violation d e = none := by
  unfold load at h
  split at h
  · simp [refuse] at h
  · rename_i hn
    intro e he
    have := List.findSome?_eq_none_iff.mp hn e he
    simpa using this

/-! ## The conformal threshold -/

inductive Threshold where
  | value (t : Nat)
  | sentinel
  deriving DecidableEq, Repr

/-- The rank `⌈(n+1)(1−α)⌉` with `α = a/b`. -/
def confRank (n a b : Nat) : Nat := ((n + 1) * (b - a) + b - 1) / b

/-- `[GM-TOP-111]`: the split-conformal threshold with its level and direction, or the sentinel. -/
@[gaimua_req "GM-TOP-111"]
def conformal (scores : List Nat) (a b : Nat) : J (Threshold × String × String) := do
  req (b > 0 && a < b && a > 0) "F-LOG-THRESHOLD-UNLEVELLED" "level" "the level α is a rational in (0, 1)"
  let k := confRank scores.length a b
  let sorted := scores.mergeSort (· ≤ ·)
  let t := if k > scores.length || k == 0 then .sentinel else .value (sorted.getD (k - 1) 0)
  pure (t, s!"{a}/{b}", "the probability of abstaining on an instance whose evidence admits a coherent reading")

@[gaimua_req "GM-TOP-111"]
theorem conformal_sentinel_iff {s : List Nat} {a b : Nat} {r : Threshold × String × String} (h : conformal s a b = .ok r) :
    r.1 = .sentinel ↔ (confRank s.length a b > s.length ∨ confRank s.length a b = 0) := by
  unfold conformal at h
  obtain ⟨_, h⟩ := req_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  split <;> simp_all

end GaiMua.Kernel.Readouts
