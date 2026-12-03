module

public import GaiMua.Core.Math.Finite
public import GaiMua.Core.Artifact.Check
public import GaiMua.Core.Licence.Records

/-!
# Chapter 10: the finite-category fragment

**The presentation (`[GM-MTH-010]`, §10.12 `FiniteCategory`).** Objects, arrows with declared domain and codomain,
an identity per object, a composition table, a universe policy and an ambient notion of sameness. `validate`
decides, on construction, that the arrows are typed, that every object has a two-sided unit, that composition is
defined exactly on the composable pairs with the right domain and codomain, and that it is associative
(`validate_sound`, `associative_sound`, `unital_sound`, `total_sound`). An adjacency list of arrows is not a
presentation: it has no identities and no composition, and is refused with `F-CAT-UNTYPED-GRAPH`.

**The presentation kinds (`[GM-MTH-012]`).** A procedure of this fragment accepts explicit finite presentations
only; a category given by generators and relations, or by an oracle, is refused as `unsupported` with
`F-CAT-PRESENTATION-MISMATCH`, the fragment of the procedure named, before any computation (`requireExplicit`).

**Pullbacks (§10.2, §10.14).** On the explicit presentation, a square is a pullback when it commutes and every cone
over the cospan factors through it by exactly one arrow; `isPullback` decides this by exhaustive search and
`isPullback_sound` states what it has checked. The equality strength of a universal property is unique isomorphism.

**Diagrams (`[GM-MTH-018]`).** A diagram is a set of path-equality obligations, tracked one by one. On an explicit
presentation an obligation is discharged by computing both composites; otherwise only a receipt discharges it. The
diagram is reported as commuting only when every obligation is discharged (`reportCommuting_sound`); the refusal
names the first open one.

**Choice levels (`[GM-MTH-016]`).** Reindexing records its level — `Property`, `Chosen` or `Split` — and the
stronger levels carry their extra obligations: selecting a pullback for every cospan incurs the functoriality of
the chosen functor, and the split level the literal functoriality laws.
-/

@[expose] public section

namespace GaiMua.Category

open Finite

structure Arrow where
  id : Nat
  src : Nat
  tgt : Nat
  deriving DecidableEq, Repr

/-- An explicit finite presentation (§10.12 `FiniteCategory`). `composition` maps `(g, f)` to `g ∘ f`. -/
structure FinCat where
  objects : List Nat
  arrows : List Arrow
  identities : List (Nat × Nat)
  composition : List ((Nat × Nat) × Nat)
  universePolicy : String
  equivalenceNotion : String

namespace FinCat

def arrow? (c : FinCat) (a : Nat) : Option Arrow := c.arrows.find? (·.id == a)
def comp? (c : FinCat) (g f : Nat) : Option Nat := c.composition.lookup (g, f)
def ident? (c : FinCat) (x : Nat) : Option Nat := c.identities.lookup x
def hom (c : FinCat) (x y : Nat) : List Arrow := c.arrows.filter (fun a => a.src == x && a.tgt == y)

def typed (c : FinCat) : Bool := c.arrows.all fun a => c.objects.contains a.src && c.objects.contains a.tgt

def distinct (c : FinCat) : Bool :=
  decide c.objects.Nodup && decide (c.arrows.map (·.id)).Nodup && decide (c.composition.map (·.1)).Nodup &&
    decide (c.identities.map (·.1)).Nodup

def unitsPresent (c : FinCat) : Bool := c.objects.all fun x =>
  match c.ident? x with
  | some i => (c.arrow? i).any fun a => a.src == x && a.tgt == x
  | none => false

def total (c : FinCat) : Bool := c.arrows.all fun f => c.arrows.all fun g =>
  f.tgt != g.src ||
    (match c.comp? g.id f.id with
     | some h => (c.arrow? h).any fun a => a.src == f.src && a.tgt == g.tgt
     | none => false)

def onlyComposable (c : FinCat) : Bool := c.composition.all fun e =>
  match c.arrow? e.1.2, c.arrow? e.1.1 with
  | some f, some g => f.tgt == g.src
  | _, _ => false

def unital (c : FinCat) : Bool := c.arrows.all fun f =>
  (match c.ident? f.src with | some i => c.comp? f.id i == some f.id | none => false) &&
  (match c.ident? f.tgt with | some i => c.comp? i f.id == some f.id | none => false)

def associative (c : FinCat) : Bool := c.arrows.all fun f => c.arrows.all fun g => c.arrows.all fun h =>
  f.tgt != g.src || g.tgt != h.src ||
    ((c.comp? g.id f.id).bind (c.comp? h.id ·) == (c.comp? h.id g.id).bind (fun hg => c.comp? hg f.id))

end FinCat

open FinCat

/-- The construction-time verification of `[GM-MTH-010]`. -/
@[gaimua_req "GM-MTH-010"]
def validate (c : FinCat) : R Unit := do
  need (!c.universePolicy.isEmpty && !c.equivalenceNotion.isEmpty) "F-CAT-UNTYPED-GRAPH"
    "a finite category carries its universe policy and its notion of sameness"
  need c.distinct "F-CAT-UNTYPED-GRAPH" "objects, arrows, identities and composition entries are each named once"
  need c.typed "F-CAT-UNTYPED-GRAPH" "an arrow has a domain or codomain that is not an object"
  need c.unitsPresent "F-CAT-UNTYPED-GRAPH" "an object has no identity arrow from itself to itself"
  need c.total "F-CAT-UNTYPED-GRAPH" "the composition table is not total on composable pairs with the right type"
  need c.onlyComposable "F-CAT-UNTYPED-GRAPH" "the composition table composes a pair that is not composable"
  need c.unital "F-CAT-UNTYPED-GRAPH" "an identity is not a two-sided unit"
  need c.associative "F-CAT-UNTYPED-GRAPH" "composition is not associative"

/-- A presentation the construction accepts is total, unital and associative, with typed arrows. -/
@[gaimua_req "GM-MTH-010"]
theorem validate_sound (c : FinCat) (h : validate c = .ok ()) :
    c.typed = true ∧ c.unitsPresent = true ∧ c.total = true ∧ c.onlyComposable = true ∧ c.unital = true ∧
      c.associative = true := by
  unfold validate at h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨h1, h⟩ := need_bind_ok h
  obtain ⟨h2, h⟩ := need_bind_ok h
  obtain ⟨h3, h⟩ := need_bind_ok h
  obtain ⟨h4, h⟩ := need_bind_ok h
  obtain ⟨h5, h⟩ := need_bind_ok h
  exact ⟨h1, h2, h3, h4, h5, need_ok h⟩

/-- Associativity, as checked: for composable `f`, `g`, `h`, `h ∘ (g ∘ f) = (h ∘ g) ∘ f` in the table. -/
@[gaimua_req "GM-MTH-010"]
theorem associative_sound (c : FinCat) (hc : c.associative = true) :
    ∀ f ∈ c.arrows, ∀ g ∈ c.arrows, ∀ h ∈ c.arrows, f.tgt = g.src → g.tgt = h.src →
      (c.comp? g.id f.id).bind (c.comp? h.id ·) = (c.comp? h.id g.id).bind (fun hg => c.comp? hg f.id) := by
  intro f hf g hg h hh e1 e2
  simp only [associative, List.all_eq_true] at hc
  have := hc f hf g hg h hh
  simp [e1, e2] at this
  exact this

/-- The units, as checked: composing with the identity of the domain or of the codomain gives the arrow back. -/
@[gaimua_req "GM-MTH-010"]
theorem unital_sound (c : FinCat) (hc : c.unital = true) :
    ∀ f ∈ c.arrows, (∃ i, c.ident? f.src = some i ∧ c.comp? f.id i = some f.id) ∧
      (∃ i, c.ident? f.tgt = some i ∧ c.comp? i f.id = some f.id) := by
  intro f hf
  simp only [unital, List.all_eq_true, Bool.and_eq_true] at hc
  obtain ⟨h1, h2⟩ := hc f hf
  constructor
  · revert h1; cases c.ident? f.src <;> simp
  · revert h2; cases c.ident? f.tgt <;> simp

/-- Totality, as checked: every composable pair has a composite with the domain of the first and the codomain of
the second. -/
@[gaimua_req "GM-MTH-010"]
theorem total_sound (c : FinCat) (hc : c.total = true) :
    ∀ f ∈ c.arrows, ∀ g ∈ c.arrows, f.tgt = g.src →
      ∃ k a, c.comp? g.id f.id = some k ∧ c.arrow? k = some a ∧ a.src = f.src ∧ a.tgt = g.tgt := by
  intro f hf g hg e
  simp only [total, List.all_eq_true, Bool.or_eq_true] at hc
  rcases hc f hf g hg with h | h
  · simp [e] at h
  · revert h
    cases hk : c.comp? g.id f.id with
    | none => simp
    | some k =>
      simp only
      cases ha : c.arrow? k with
      | none => simp
      | some a =>
        simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq]
        intro ⟨h1, h2⟩
        exact ⟨k, a, rfl, ha, h1, h2⟩

/-! ## Presentation kinds -/

/-- The three presentations of a category the specification distinguishes. -/
inductive Presentation where
  | explicit
  | generatorsRelations
  | oracle
  deriving DecidableEq, Repr

def Presentation.ofWire : String → Option Presentation
  | "Explicit" => some .explicit
  | "GeneratorsRelations" => some .generatorsRelations
  | "Oracle" => some .oracle
  | _ => none

/-- `[GM-MTH-012]`: a procedure for explicit finite presentations refuses the other two before computing. -/
@[gaimua_req "GM-MTH-012"]
def requireExplicit (procedure : String) (p : Presentation) : R Unit :=
  match p with
  | .explicit => .ok ()
  | .generatorsRelations => .error ("F-CAT-PRESENTATION-MISMATCH",
      s!"unsupported: {procedure} accepts the fragment Explicit finite presentation; the input is GeneratorsRelations")
  | .oracle => .error ("F-CAT-PRESENTATION-MISMATCH",
      s!"unsupported: {procedure} accepts the fragment Explicit finite presentation; the input is Oracle")

/-- A procedure of the explicit fragment runs only on an explicit presentation. -/
@[gaimua_req "GM-MTH-012"]
theorem requireExplicit_ok (s : String) (p : Presentation) (h : requireExplicit s p = .ok ()) :
    p = .explicit := by
  cases p <;> simp_all [requireExplicit]

/-! ## Pullbacks on the explicit presentation -/

/-- The square `p : P → A`, `q : P → B` over the cospan `f : A → C`, `g : B → C` commutes, and every cone
`(x : X → A, y : X → B)` with `f ∘ x = g ∘ y` factors through it by exactly one arrow `u : X → P`. -/
def isPullback (c : FinCat) (f g p q : Arrow) : Bool :=
  f.tgt == g.tgt && p.tgt == f.src && q.tgt == g.src && p.src == q.src &&
  (c.comp? f.id p.id).isSome && c.comp? f.id p.id == c.comp? g.id q.id &&
  c.objects.all fun x => (c.hom x f.src).all fun a => (c.hom x g.src).all fun b =>
    c.comp? f.id a.id != c.comp? g.id b.id || (c.comp? f.id a.id).isNone ||
      ((c.hom x p.src).filter fun u => c.comp? p.id u.id == some a.id && c.comp? q.id u.id == some b.id).length == 1

/-- A square judged a pullback commutes, and each cone over the cospan has exactly one mediating arrow. -/
@[gaimua_req "GM-MTH-013"]
theorem isPullback_sound (c : FinCat) (f g p q : Arrow) (h : isPullback c f g p q = true) :
    c.comp? f.id p.id = c.comp? g.id q.id ∧
    ∀ x ∈ c.objects, ∀ a ∈ c.hom x f.src, ∀ b ∈ c.hom x g.src, (c.comp? f.id a.id).isSome →
      c.comp? f.id a.id = c.comp? g.id b.id →
      ((c.hom x p.src).filter fun u => c.comp? p.id u.id == some a.id && c.comp? q.id u.id == some b.id).length = 1 := by
  simp only [isPullback, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hc⟩, hu⟩ := h
  refine ⟨hc, fun x hx a ha b hb hs he => ?_⟩
  rcases hu x hx a ha b hb with (h1 | h1) | h1
  · exact absurd he h1
  · simp [h1] at hs
  · exact h1

/-! ## Limits outside the computable fragment -/

/-- What a limit request returns: the limit with its cone, or the universal property as obligations. -/
inductive LimitAnswer where
  | limit (obj : Nat) (p q : Arrow)
  | obligation (construction : String) (existence uniqueness : String) (naturality : List String)
  deriving DecidableEq, Repr

/-- `[GM-MTH-013]`: the pullback of a cospan, searched exhaustively among the squares of the explicit presentation
and returned only when it passes `isPullback`; when no square does, the universal property is returned as its
three obligations, and no candidate object is produced. -/
@[gaimua_req "GM-MTH-013"]
def pullbackOf (c : FinCat) (f g : Arrow) : LimitAnswer :=
  match ((c.arrows.flatMap fun p => c.arrows.map fun q => (p, q)).find? fun pq => isPullback c f g pq.1 pq.2) with
  | some (p, q) => .limit p.src p q
  | none => .obligation "Limit" s!"a cone over the cospan ({f.id}, {g.id}) exists"
      s!"every cone over ({f.id}, {g.id}) factors through it uniquely"
      [s!"the comparison of cones over ({f.id}, {g.id}) is natural"]

/-- A returned limit is a square that the checker verified as a pullback. -/
@[gaimua_req "GM-MTH-013"]
theorem pullbackOf_sound (c : FinCat) (f g p q : Arrow) (o : Nat) (h : pullbackOf c f g = .limit o p q) :
    isPullback c f g p q = true ∧ o = p.src := by
  unfold pullbackOf at h
  split at h
  · rename_i p' q' hf
    cases h
    exact ⟨by simpa using List.find?_some hf, rfl⟩
  · cases h

/-! ## Diagrams as path-equality obligations -/

/-- One path-equality obligation: two composable paths (arrows in the order applied) and a receipt, if any. -/
structure PathObligation where
  id : String
  left : List Nat
  right : List Nat
  receipt : Option String
  deriving DecidableEq, Repr

/-- The composite of a path, applied first to last; `none` when a step does not compose. -/
def composite (c : FinCat) : List Nat → Option Nat
  | [] => none
  | a :: rest => rest.foldl (fun acc b => acc.bind fun k => c.comp? b k) (some a)

/-- An obligation is discharged by computation on an explicit presentation or by a receipt. -/
def discharged (c : Option FinCat) (o : PathObligation) : Bool :=
  o.receipt.isSome ||
    match c with
    | some c => (composite c o.left).isSome && composite c o.left == composite c o.right
    | none => false

/-- `[GM-MTH-018]`: the diagram is reported as commuting only when every obligation is discharged. -/
@[gaimua_req "GM-MTH-018"]
def reportCommuting (c : Option FinCat) (obs : List PathObligation) : R Unit :=
  match obs.find? (fun o => !discharged c o) with
  | some o => .error ("F-CAT-DIAGRAM-UNDISCHARGED", s!"the path-equality obligation {o.id} is open")
  | none => if obs.isEmpty then .error ("F-CAT-DIAGRAM-UNDISCHARGED", "a diagram carries its path-equality obligations")
    else .ok ()

/-- A diagram reported as commuting has every one of its path-equality obligations discharged. -/
@[gaimua_req "GM-MTH-018"]
theorem reportCommuting_sound (c : Option FinCat) (obs : List PathObligation) (h : reportCommuting c obs = .ok ()) :
    ∀ o ∈ obs, discharged c o = true := by
  intro o ho
  unfold reportCommuting at h
  split at h
  · cases h
  · rename_i hn
    have := List.find?_eq_none.mp hn o ho
    simpa using this

/-! ## Choice levels -/

inductive ChoiceLevel where
  | property
  | chosen
  | split
  deriving DecidableEq, Repr

def ChoiceLevel.ofWire : String → Option ChoiceLevel
  | "Property" => some .property
  | "Chosen" => some .chosen
  | "Split" => some .split
  | _ => none

/-- The extra obligations each level incurs, carried at status `O` (§10.6, [S01, Vol. I, §11.0, p. 263]). -/
def ChoiceLevel.extra : ChoiceLevel → List String
  | .property => []
  | .chosen => ["chosen-pullback-functor-functoriality"]
  | .split => ["chosen-pullback-functor-functoriality", "reindexing-laws-hold-literally"]

/-- `[GM-MTH-016]`: reindexing names its level and carries the level's extra obligations. -/
@[gaimua_req "GM-MTH-016"]
def reindex (level : Option String) (extra : List String) : R ChoiceLevel :=
  match level.bind ChoiceLevel.ofWire with
  | none => .error ("F-CAT-CHOICE-UNDECLARED", "reindexing declares its choice level: Property, Chosen or Split")
  | some l =>
    match l.extra.find? (fun o => !extra.contains o) with
    | some o => .error ("F-CAT-CHOICE-UNDECLARED", s!"the level incurs the obligation {o}, which is not carried")
    | none => .ok l

/-- An admitted reindexing has a declared level and carries every extra obligation of that level. -/
@[gaimua_req "GM-MTH-016"]
theorem reindex_sound (level : Option String) (extra : List String) (l : ChoiceLevel)
    (h : reindex level extra = .ok l) : ∀ o ∈ l.extra, o ∈ extra := by
  intro o ho
  unfold reindex at h
  split at h
  · cases h
  · rename_i l' _
    split at h
    · cases h
    · rename_i hn
      cases h
      have := List.find?_eq_none.mp hn o ho
      simpa using this

/-! ## JSON -/

/-- A decimal numeral, by structural recursion on its characters (no well-founded recursion on the trusted path). -/
def digits : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc => if c.isDigit then digits cs (acc * 10 + (c.toNat - '0'.toNat)) else none

def numeral (s : String) : Option Nat := if s.isEmpty then none else digits s.toList 0

def natOf (j : Json) : Option Nat :=
  match j with
  | .int i => if 0 ≤ i then some i.toNat else none
  | _ => none

def nats (j : Json) (k : String) : List Nat := ((j.getArr? k).getD []).filterMap natOf

/-- The record of §10.12 (`FiniteCategory`), generated from its record table: an untyped adjacency list lacks
`identities` and `composition`. -/
def shape : Check.Shape := Licence.Records.s_FiniteCategory

def ofJson (j : Json) : Except Check.Refusal FinCat := do
  Check.check shape j
  let arrow (a : Json) : Option Arrow := do
    let i ← (a.get? "id").bind natOf
    let s ← (a.get? "source").bind natOf
    let t ← (a.get? "target").bind natOf
    pure ⟨i, s, t⟩
  let arrs := ((j.getArr? "arrows").getD []).map arrow
  if arrs.any Option.isNone then
    throw ⟨"F-CAT-UNTYPED-GRAPH", "arrows", "an arrow carries its id, source and target"⟩
  -- `identities : map<ObjectId, ArrowId>`: an object from each object's identifier to its identity arrow
  let ids := match j.get? "identities" with
    | some (.obj kvs) => kvs.filterMap fun (k, v) => do pure ((← numeral k), (← natOf v))
    | _ => []
  let comps := ((j.getArr? "composition").getD []).filterMap fun e => do
    let g ← (e.get? "outer").bind natOf
    let f ← (e.get? "inner").bind natOf
    let r ← (e.get? "result").bind natOf
    pure ((g, f), r)
  pure ⟨nats j "objects", arrs.filterMap id, ids, comps, (j.getStr? "universe_policy").getD "",
    (j.getStr? "equivalence_notion").getD ""⟩

end GaiMua.Category
