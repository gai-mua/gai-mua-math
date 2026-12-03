module

public import GaiMua.Core.Math.Site

/-!
# Topologies and sub-toposes of a finite presheaf topos (Chapters 12 and 35)

The presheaf topos on a finite poset has, at `u`, the subobject classifier `Ω(u)`: the sieves on `u`, that is the
down-closed subsets of `↓u` (`Site.allSieves`). Restriction along `v ≤ u` is intersection with `↓v`.

**Lawvere–Tierney topologies (`[GM-SIT-049]`).** A topology is an endomorphism `j : Ω → Ω` — one map `j_u` on each
`Ω(u)`, natural in `u` — satisfying its three equations: `j ∘ true = true`, `j ∘ j = j` and `j ∘ ∧ = ∧ ∘ (j × j)`.
`checkTopology` decides all of them on the declared table and `topology_sound` states them. A nucleus on a frame is
recorded as a topology only through the nucleus–sublocale–subtopos correspondence on a stated localic topos;
otherwise it is refused (`F-SIT-TOPOLOGY-CONFLATED`).

**Competence regions and experts (`[GM-TOP-136]`, `[GM-TOP-137]`).** A subterminal object of the presheaf topos is a
down-closed set of objects (`region_sound`); an expert identifier is not one (`F-MOE-ID-AS-REGION`). The open
sub-topos of a region is presheaves on the region, essential, with the adjoint triple `j_! ⊣ j^* ⊣ j_*` recorded;
a closed sub-topos does not carry the left extension (`F-MOE-CLOSED-AS-OPEN`).
-/

@[expose] public section

namespace GaiMua.Subtopos

open Finite Site

/-- Two lists name the same set. -/
def sameSet (a b : List Nat) : Bool := a.all b.contains && b.all a.contains

/-- `S ∧ T` and the restriction of a sieve on `u` to `v ≤ u`. -/
def inter (a b : List Nat) : List Nat := a.filter b.contains
def restrictTo (P : Poset) (s : List Nat) (v : Nat) : List Nat := s.filter (P.leq · v)

/-- A declared map on `Ω`: at each object, a list of (argument, value) pairs. -/
abbrev Table := List (Nat × List (List Nat × List Nat))

def apply? (j : Table) (u : Nat) (s : List Nat) : Option (List Nat) :=
  (((j.lookup u).getD []).find? fun e => sameSet e.1 s).map (·.2)

/-- The value is one more sieve on `u`. -/
def isSieve (P : Poset) (u : Nat) (s : List Nat) : Bool := (allSieves P u).any (sameSet s ·)

/-- `j_u` is the value of `j` at `u`, compared up to the set it names. -/
def agrees (j : Table) (u : Nat) (s t : List Nat) : Bool := (apply? j u s).any (sameSet · t)

def total (P : Poset) (j : Table) : Bool := P.objects.all fun u => (allSieves P u).all fun s =>
  (apply? j u s).any (isSieve P u)

def preservesTrue (P : Poset) (j : Table) : Bool := P.objects.all fun u => agrees j u (P.down u) (P.down u)

def idempotent (P : Poset) (j : Table) : Bool := P.objects.all fun u => (allSieves P u).all fun s =>
  match apply? j u s with
  | some t => agrees j u t t
  | none => false

def preservesMeets (P : Poset) (j : Table) : Bool := P.objects.all fun u => (allSieves P u).all fun s =>
  (allSieves P u).all fun t =>
    match apply? j u s, apply? j u t with
    | some a, some b => agrees j u (inter s t) (inter a b)
    | _, _ => false

def natural (P : Poset) (j : Table) : Bool := P.objects.all fun u => (P.down u).all fun v =>
  (allSieves P u).all fun s =>
    match apply? j u s with
    | some a => agrees j v (restrictTo P s v) (restrictTo P a v)
    | none => false

/-- How a topology is presented. -/
inductive Presentation where
  | endomorphism
  | nucleus (correspondence : Option String) (localicTopos : Option String)

def checkPresentation (pres : Presentation) : R Unit :=
  match pres with
  | .endomorphism => .ok ()
  | .nucleus c l =>
    need (c == some "NucleusSublocaleSubtopos" && l.isSome) "F-SIT-TOPOLOGY-CONFLATED"
      "a nucleus on a frame is a Lawvere–Tierney topology only through the nucleus–sublocale–subtopos correspondence on a stated localic topos"

def checkTable (P : Poset) (j : Table) : R Unit := do
  validatePoset P
  need (total P j) "F-SIT-TOPOLOGY-CONFLATED" "j is not a map Ω → Ω: some sieve has no value, or its value is not a sieve"
  need (preservesTrue P j) "F-SIT-TOPOLOGY-CONFLATED" "j ∘ true ≠ true: the maximal sieve is not fixed"
  need (idempotent P j) "F-SIT-TOPOLOGY-CONFLATED" "j ∘ j ≠ j: the map is not idempotent"
  need (preservesMeets P j) "F-SIT-TOPOLOGY-CONFLATED" "j ∘ ∧ ≠ ∧ ∘ (j × j): the map does not preserve meets"
  need (natural P j) "F-SIT-TOPOLOGY-CONFLATED" "j is not natural: it does not commute with restriction"

/-- `[GM-SIT-049]`: the topology, verified on the declared table. -/
@[gaimua_req "GM-SIT-049"]
def checkTopology (P : Poset) (pres : Presentation) (j : Table) : R Unit := do
  checkPresentation pres
  checkTable P j

/-- **An accepted table satisfies the three equations of a topology, and is natural.** -/
@[gaimua_req "GM-SIT-049"]
theorem topology_sound (P : Poset) (pres : Presentation) (j : Table) (h : checkTopology P pres j = .ok ()) :
    (∀ u ∈ P.objects, agrees j u (P.down u) (P.down u) = true) ∧
    (∀ u ∈ P.objects, ∀ s ∈ allSieves P u, ∃ t, apply? j u s = some t ∧ agrees j u t t = true) ∧
    (∀ u ∈ P.objects, ∀ s ∈ allSieves P u, ∀ t ∈ allSieves P u, ∃ a b, apply? j u s = some a ∧
      apply? j u t = some b ∧ agrees j u (inter s t) (inter a b) = true) ∧
    (∀ u ∈ P.objects, ∀ v ∈ P.down u, ∀ s ∈ allSieves P u, ∃ a, apply? j u s = some a ∧
      agrees j v (restrictTo P s v) (restrictTo P a v) = true) := by
  unfold checkTopology at h
  obtain ⟨u0, -, hk⟩ := bind_ok h
  cases u0
  unfold checkTable at hk
  obtain ⟨u1, -, hk⟩ := bind_ok hk
  cases u1
  obtain ⟨-, hk⟩ := need_bind_ok hk
  obtain ⟨h1, hk⟩ := need_bind_ok hk
  obtain ⟨h2, hk⟩ := need_bind_ok hk
  obtain ⟨h3, hk⟩ := need_bind_ok hk
  have h4 := need_ok hk
  simp only [preservesTrue, idempotent, preservesMeets, natural, List.all_eq_true] at h1 h2 h3 h4
  refine ⟨h1, fun u hu s hs => ?_, fun u hu s hs t ht => ?_, fun u hu v hv s hs => ?_⟩
  · have := h2 u hu s hs
    revert this
    cases apply? j u s with
    | none => simp
    | some t => exact fun e => ⟨t, rfl, e⟩
  · have := h3 u hu s hs t ht
    revert this
    cases ha : apply? j u s with
    | none => simp
    | some a =>
      cases hb : apply? j u t with
      | none => simp
      | some b => exact fun e => ⟨a, b, rfl, rfl, e⟩
  · have := h4 u hu v hv s hs
    revert this
    cases apply? j u s with
    | none => simp
    | some a => exact fun e => ⟨a, rfl, e⟩

/-! ## Competence regions and experts -/

/-- How a competence region is given: by its objects, or by an expert identifier alone. -/
inductive Region where
  | objects (us : List Nat)
  | identifier (id : String)

/-- A set of objects is a subterminal object of the presheaf topos exactly when it is down-closed. -/
def subterminal (P : Poset) (us : List Nat) : Bool :=
  us.all fun u => P.objects.contains u && (P.down u).all us.contains

/-- `[GM-TOP-136]`: the region, as a subterminal object. -/
@[gaimua_req "GM-TOP-136"]
def checkRegion (P : Poset) (r : Region) : R (List Nat) :=
  match r with
  | .identifier id => .error ("F-MOE-ID-AS-REGION",
      s!"the expert identifier {id} is not a competence region; a subterminal object of the ambient topos is required")
  | .objects us =>
    if subterminal P us then .ok us
    else .error ("F-MOE-ID-AS-REGION", "the set of objects is not down-closed, so it is not a subterminal object")

/-- **An accepted region is down-closed.** -/
@[gaimua_req "GM-TOP-136"]
theorem region_sound (P : Poset) (r : Region) (us : List Nat) (h : checkRegion P r = .ok us) :
    ∀ u ∈ us, u ∈ P.objects ∧ ∀ v ∈ P.down u, v ∈ us := by
  cases r with
  | identifier id => simp [checkRegion] at h
  | objects vs =>
    simp only [checkRegion] at h
    split at h
    · rename_i hs
      cases h
      intro u hu
      simp only [subterminal, List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hs
      exact ⟨(hs u hu).1, fun v hv => (hs u hu).2 v hv⟩
    · cases h

inductive Kind where
  | open_
  | closed

/-- `[GM-TOP-137]`: the expert as a sub-topos of its region. The open sub-topos is presheaves on the region, with
its adjoint triple recorded; a closed sub-topos claiming the left extension is refused. -/
@[gaimua_req "GM-TOP-137"]
def realiseExpert (P : Poset) (r : Region) (k : Kind) (claimsLeft : Bool) : R (List (String × String)) := do
  let us ← checkRegion P r
  match k with
  | .closed =>
    need (!claimsLeft) "F-MOE-CLOSED-AS-OPEN"
      "a closed sub-topos carries the dual recollement and no left extension; an expert is the open sub-topos of its region"
    pure [("kind", "Closed"), ("left_extension", "absent")]
  | .open_ =>
    pure [("kind", "Open"), ("region", toString us),
      ("left_extension", "j_!: extension by the empty set off the region"),
      ("inverse_image", "j^*: restriction to the region"),
      ("direct_image", "j_*: the right Kan extension along the inclusion"),
      ("essential", "j_! ⊣ j^* ⊣ j_*")]

/-- **An open realisation records its essential adjoint triple.** -/
@[gaimua_req "GM-TOP-137"]
theorem open_records_triple (P : Poset) (r : Region) (claims : Bool) (out : List (String × String))
    (h : realiseExpert P r .open_ claims = .ok out) :
    (out.lookup "left_extension").isSome ∧ (out.lookup "inverse_image").isSome ∧ (out.lookup "direct_image").isSome := by
  unfold realiseExpert at h
  obtain ⟨us, -, h⟩ := bind_ok h
  simp only at h
  cases h
  simp

end GaiMua.Subtopos
