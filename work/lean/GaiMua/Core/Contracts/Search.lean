module

public import GaiMua.Core.Contracts.Classes
public import GaiMua.Core.Universe.MinimalExtension
public import GaiMua.Core.Universe.Authoring
public import GaiMua.Core.Language.Notation
public import GaiMua.Core.Language.Grammar
public import GaiMua.Core.Language.Lexicon

/-!
# The checkers of the M3 bounded and heuristic contracts (ring R1)

The search of each contract runs in ring R2 (`GaiMua.JudgeSearch`); every candidate it returns, and every proposal
supplied from outside, is accepted only by the checker here.

* **ALG-074** (anabelian): a reconstruction collision — two finite groups agreeing on the claimed invariant and told
  apart by a certified invariant (`isoAbelian`: an isomorphism preserves commutativity).
* **ALG-124** (pro-étale): a bounded presented atlas — a v-cover of the finite model, an equivalence relation with
  surjective projections and a monic diagonal; its classes partition the space (`classes_partition`); the
  representability obligations are emitted, never discharged.
* **ALG-082, 083, 086, 087, 094** (GMUS, Horn worlds): deficits are underivable obligations (`deficit_sound`), operators
  are registered and their requirements derivable, routes derive the task (`route_sound`), a materialised fragment is
  a checked derivation (`checkDerivation_sound`), a settling experiment is derivable in exactly one theory
  (`settles_sound`).
* **ALG-092, 093** (GRA): events at exact spans of registered operators; graph cells attributed to event spans, and a
  square is a commutativity obligation.
* **ALG-096, 097, 098** (GMLS): lexemes free of collision and confusion and linked to their spans; notation tables
  that round-trip the corpus under both parsers; packages under which every example is formed at its sort.
* **ALG-105, 106, 107** (GCA, GDRA): covers that cover; disagreements on overlaps over every local section; descent
  DAGs ranked local < pair < triple < glue over every non-empty overlap, in the cochain direction of CANON-013.
-/

@[expose] public section

namespace GaiMua.Contracts.Search

open Finite

/-! ## ALG-074: finite groups by their tables -/

structure Group where
  n : Nat
  table : List (List Nat)
  e : Nat
  deriving DecidableEq, Repr

def Group.mul (G : Group) (a b : Nat) : Nat := (G.table.getD a []).getD b 0

def Group.elems (G : Group) : List Nat := List.range G.n

def Group.inv (G : Group) (a : Nat) : Nat := (G.elems.find? fun b => G.mul a b == G.e).getD G.e

def Group.isGroup (G : Group) : Bool :=
  G.table.length == G.n && G.table.all (·.length == G.n) && decide (G.e < G.n) &&
  G.elems.all (fun a => G.elems.all fun b => decide (G.mul a b < G.n)) &&
  G.elems.all (fun a => G.mul G.e a == a && G.mul a G.e == a) &&
  G.elems.all (fun a => G.elems.any fun b => G.mul a b == G.e && G.mul b a == G.e) &&
  G.elems.all fun a => G.elems.all fun b => G.elems.all fun c => G.mul (G.mul a b) c == G.mul a (G.mul b c)

def Group.abelian (G : Group) : Bool := G.elems.all fun a => G.elems.all fun b => G.mul a b == G.mul b a

def Group.order (G : Group) (a : Nat) : Nat :=
  ((List.range G.n).find? fun k => (List.range (k + 1)).foldl (fun x _ => G.mul x a) G.e == G.e).map (· + 1) |>.getD 0

def Group.center (G : Group) : Nat := (G.elems.filter fun a => G.elems.all fun b => G.mul a b == G.mul b a).length

/-- The invariants a claim may name. -/
def invariant (G : Group) : String → Option (List Nat)
  | "order_statistics" => some ((G.elems.map G.order).mergeSort (· ≤ ·))
  | "order" => some [G.n]
  | "center_size" => some [G.center]
  | "abelian" => some [if G.abelian then 1 else 0]
  | _ => none

/-- An isomorphism of tables: a bijection onto `[0, n')` that is multiplicative. -/
structure Iso (G H : Group) where
  f : Nat → Nat
  maps : ∀ a < G.n, f a < H.n
  onto : ∀ y < H.n, ∃ a < G.n, f a = y
  hom : ∀ a < G.n, ∀ b < G.n, f (G.mul a b) = H.mul (f a) (f b)
  inj : ∀ a < G.n, ∀ b < G.n, f a = f b → a = b

theorem abelian_iff (G : Group) : G.abelian = true ↔ ∀ a < G.n, ∀ b < G.n, G.mul a b = G.mul b a := by
  simp [Group.abelian, Group.elems, List.all_eq_true]

/-- **An isomorphism preserves commutativity**: the certified distinguishing invariant. -/
@[gaimua_req "GM-ALG-074"]
theorem isoAbelian {G H : Group} (i : Iso G H) (hG : G.abelian = true) : H.abelian = true := by
  rw [abelian_iff] at hG ⊢
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := i.onto x hx
  obtain ⟨b, hb, rfl⟩ := i.onto y hy
  rw [← i.hom a ha b hb, ← i.hom b hb a ha, hG a ha b hb]

theorem closed_of_isGroup {G : Group} (h : G.isGroup = true) : ∀ a < G.n, ∀ b < G.n, G.mul a b < G.n := by
  simp only [Group.isGroup, Group.elems, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h.1.1.1.2

/-- **An isomorphism reflects commutativity** on a group. -/
theorem isoAbelian_rev {G H : Group} (i : Iso G H) (hG : G.isGroup = true) (hH : H.abelian = true) :
    G.abelian = true := by
  rw [abelian_iff] at hH ⊢
  intro a ha b hb
  have hc := closed_of_isGroup hG
  apply i.inj _ (hc a ha b hb) _ (hc b hb a ha)
  rw [i.hom a ha b hb, i.hom b hb a ha, hH _ (i.maps a ha) _ (i.maps b hb)]

/-- A collision: both are groups, the claimed invariant agrees, commutativity differs. -/
def collision (claimed : String) (G H : Group) : Bool :=
  G.isGroup && H.isGroup && (invariant G claimed).isSome && invariant G claimed == invariant H claimed &&
  G.abelian != H.abelian

/-- **A checked collision is a counterexample**: the claimed invariant agrees and no isomorphism exists. -/
@[gaimua_req "GM-ALG-074"]
theorem collision_sound {c : String} {G H : Group} (h : collision c G H = true) :
    invariant G c = invariant H c ∧ (Iso G H → False) := by
  simp only [collision, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hG, _⟩, _⟩, he⟩, hne⟩ := h
  refine ⟨he, fun i => hne ?_⟩
  cases hg : G.abelian
  · cases hh : H.abelian
    · rfl
    · rw [isoAbelian_rev i hG hh] at hg; cases hg
  · rw [isoAbelian i hg]

/-! ## ALG-124: a bounded presented atlas -/

structure Atlas where
  points : Nat
  charts : List (List Nat)
  rel : List (Nat × Nat)
  topology : String
  deriving DecidableEq, Repr

def Atlas.relB (A : Atlas) (x y : Nat) : Bool := A.rel.contains (x, y)

def Atlas.pts (A : Atlas) : List Nat := List.range A.points

def Atlas.cover (A : Atlas) : Bool := A.pts.all fun x => A.charts.any (·.contains x)

def Atlas.equivalence (A : Atlas) : Bool :=
  A.pts.all (fun x => A.relB x x) && A.rel.all (fun (x, y) => A.relB y x && decide (x < A.points) && decide (y < A.points)) &&
  A.rel.all fun (x, y) => A.rel.all fun (y', z) => y != y' || A.relB x z

def Atlas.diagonalMonic (A : Atlas) : Bool := A.rel.eraseDups.length == A.rel.length

def Atlas.classOf (A : Atlas) (x : Nat) : List Nat := A.pts.filter (A.relB x)

def Atlas.classes (A : Atlas) : List (List Nat) := (A.pts.map A.classOf).eraseDups

def atlasObligations : List String :=
  ["the chart family is a v-cover in the ambient category of perfectoid spaces",
   "the relation is a pro-étale equivalence relation of perfectoid spaces",
   "the projections are pro-étale and the diagonal is quasi-compact"]

/-- The bounded checks, each named. -/
@[gaimua_req "GM-ALG-123" "GM-ALG-133"]
def checkAtlas (A : Atlas) (bound : Nat) : R Unit := do
  need (A.topology == "v") "F-DER-LABELS-INTERCHANGED" s!"the atlas is checked against the v topology, not {A.topology}"
  need (decide (A.points ≤ bound)) "F-DER-BOUNDED-AS-REPRESENTABLE" s!"{A.points} points exceed the bound {bound}"
  need A.cover "F-DER-BOUNDED-AS-REPRESENTABLE" "the charts do not jointly cover the space: not a v-cover of the model"
  need A.equivalence "F-DER-BOUNDED-AS-REPRESENTABLE" "the relation is not an equivalence relation: no quotient"
  need A.diagonalMonic "F-DER-BOUNDED-AS-REPRESENTABLE" "the diagonal is not a monomorphism"

theorem rel_symm {A : Atlas} (h : A.equivalence = true) {x y : Nat} (hxy : A.relB x y = true) : A.relB y x = true := by
  simp only [Atlas.equivalence, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.2 (x, y) (List.contains_iff_mem.mp hxy)
  exact this.1.1

theorem rel_trans {A : Atlas} (h : A.equivalence = true) {x y z : Nat} (hxy : A.relB x y = true)
    (hyz : A.relB y z = true) : A.relB x z = true := by
  simp only [Atlas.equivalence, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 (x, y) (List.contains_iff_mem.mp hxy) (y, z) (List.contains_iff_mem.mp hyz)
  simpa using this

/-- **Classes partition the model**: two classes sharing a point are equal. -/
@[gaimua_req "GM-ALG-133"]
theorem classes_partition {A : Atlas} (h : A.equivalence = true) {x y z : Nat} (hx : z ∈ A.classOf x)
    (hy : z ∈ A.classOf y) : A.classOf x = A.classOf y := by
  simp only [Atlas.classOf, List.mem_filter] at hx hy
  have hxy : A.relB x y = true := rel_trans h hx.2 (rel_symm h hy.2)
  unfold Atlas.classOf
  apply List.filter_congr
  intro w _
  cases hw : A.relB x w <;> cases hw' : A.relB y w
  · rfl
  · exact absurd (rel_trans h hxy hw') (by simp [hw])
  · exact absurd (rel_trans h (rel_symm h hxy) hw) (by simp [hw'])
  · rfl

/-! ## ALG-082, 083, 086, 087, 094: Horn worlds -/

open Universe.MinimalExtension

/-- A deficit: an obligation the world does not derive, in a world whose constraints hold. -/
def deficit (W : World) (q : Atom) : Bool :=
  !(cl W.rules).contains q && W.constraints.all fun k => !k.all (cl W.rules).contains

@[gaimua_req "GM-ALG-095"]
theorem deficit_sound {W : World} {q : Atom} (h : deficit W q = true) : ¬ Derives W.rules q := by
  intro hd
  simp only [deficit, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  have := (mem_cl W.rules q).mpr hd
  simp at h
  exact h.1 this

/-- The impact of a deficit: the rules it blocks. -/
def impact (W : World) (q : Atom) : Nat := (W.rules.filter fun r => r.body.contains q).length

/-- An operator of the approved corpus. -/
structure Operator where
  id : String
  handles : List String
  requires : List Atom
  source : String
  basis : String
  deriving DecidableEq, Repr

def registeredOperators : List String := Universe.Authoring.foundationIds ++ Universe.Authoring.transformationIds

def operatorOk (W : World) (kind : String) (o : Operator) : Bool :=
  registeredOperators.contains o.id && o.handles.contains kind && o.requires.all (cl W.rules).contains &&
  !o.source.isEmpty && o.basis == "approved_corpus"

theorem operatorOk_sound {W : World} {k : String} {o : Operator} (h : operatorOk W k o = true) :
    o.id ∈ registeredOperators ∧ ∀ a ∈ o.requires, Derives W.rules a := by
  simp only [operatorOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact ⟨h.1.1.1.1, fun a ha => (mem_cl _ _).mp (h.1.1.2 a ha)⟩

/-- A route: the task's goal is derivable in the world. -/
def routes (rules : List Rule) (goal : Atom) : Bool := (cl rules).contains goal

@[gaimua_req "GM-ALG-095"]
theorem route_sound {rs : List Rule} {g : Atom} (h : routes rs g = true) : Derives rs g :=
  (mem_cl rs g).mp (List.contains_iff_mem.mp h)

/-- A derivation certificate: each step names the rule and its head; the body was derived earlier. -/
def checkDerivationAux (R : List Rule) : List Atom → List (Atom × Nat) → Bool
  | _, [] => true
  | seen, (a, i) :: rest =>
    match R[i]? with
    | some r => r.head == a && r.body.all seen.contains && checkDerivationAux R (a :: seen) rest
    | none => false

def checkDerivation (R : List Rule) (cert : List (Atom × Nat)) : Bool := checkDerivationAux R [] cert

theorem checkDerivationAux_sound (R : List Rule) : ∀ (seen : List Atom) (cert : List (Atom × Nat)),
    (∀ a ∈ seen, Derives R a) → checkDerivationAux R seen cert = true → ∀ p ∈ cert, Derives R p.1
  | _, [], _, _ => by simp
  | seen, (a, i) :: rest, hs, h => by
    simp only [checkDerivationAux] at h
    split at h
    · rename_i r hr
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
      obtain ⟨⟨rfl, hb⟩, hrest⟩ := h
      have hd : Derives R r.head := .rule r (List.mem_of_getElem? hr) fun b hb' => hs b (hb b hb')
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hd
      · exact checkDerivationAux_sound R (r.head :: seen) rest
          (fun b hb' => by rcases List.mem_cons.mp hb' with rfl | hb' <;> first | exact hd | exact hs b hb') hrest p hp
    · cases h

/-- **A materialised fragment is derived**: every atom of a checked certificate is derivable. -/
@[gaimua_req "GM-ALG-095"]
theorem checkDerivation_sound {R : List Rule} {cert : List (Atom × Nat)} (h : checkDerivation R cert = true) :
    ∀ p ∈ cert, Derives R p.1 :=
  checkDerivationAux_sound R [] cert (by simp) h

/-- An experiment settles two theories when exactly one derives it. -/
def settles (T₁ T₂ : List Rule) (e : Atom) : Bool := (cl T₁).contains e != (cl T₂).contains e

@[gaimua_req "GM-ALG-108"]
theorem settles_sound {T₁ T₂ : List Rule} {e : Atom} (h : settles T₁ T₂ e = true) :
    (Derives T₁ e ∧ ¬ Derives T₂ e) ∨ (¬ Derives T₁ e ∧ Derives T₂ e) := by
  simp only [settles, bne_iff_ne, ne_eq] at h
  have h1 := mem_cl T₁ e
  have h2 := mem_cl T₂ e
  cases c1 : (cl T₁).contains e <;> cases c2 : (cl T₂).contains e <;> simp_all

/-! ## ALG-092, 093: operator events and the attributed graph -/

abbrev Corpus := List (String × List String)

/-- An event: a registered operator applied at an exact span: the operator token and its arguments. -/
structure Event where
  doc : String
  offset : Nat
  op : String
  args : List String
  basis : String
  deriving DecidableEq, Repr

def checkEvent (corpus : Corpus) (ops : List (String × Nat)) (ev : Event) : Bool :=
  ev.basis == "extraction_grammar" && (ops.lookup ev.op == some ev.args.length) &&
  match corpus.lookup ev.doc with
  | some toks => (toks.drop ev.offset).take (ev.args.length + 1) == ev.op :: ev.args
  | none => false

@[gaimua_req "GM-ALG-106"]
theorem checkEvent_sound {c : Corpus} {ops : List (String × Nat)} {ev : Event} (h : checkEvent c ops ev = true) :
    ev.basis = "extraction_grammar" ∧ ∃ toks, c.lookup ev.doc = some toks ∧
      (toks.drop ev.offset).take (ev.args.length + 1) = ev.op :: ev.args := by
  simp only [checkEvent, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, _⟩, h3⟩ := h
  refine ⟨h1, ?_⟩
  split at h3
  · rename_i toks ht; exact ⟨toks, ht, by simpa using h3⟩
  · cases h3

/-- A 1-cell of the graph: an event of arity two read as an arrow, attributed to its span. -/
def edgeOf (ev : Event) : Option (String × String × String) :=
  match ev.args with
  | [a, b] => some (a, b, s!"{ev.doc}@{ev.offset}")
  | _ => none

/-- A 2-cell candidate: two composable pairs with one source and one target; a commutativity obligation. -/
def squares (es : List (String × String × String)) : List (List String) :=
  es.flatMap fun (a, b, s₁) => es.flatMap fun (b', d, s₂) => es.flatMap fun (a', c, s₃) => es.filterMap fun (c', d', s₄) =>
    if b == b' && a == a' && c == c' && d == d' && b != c then some [a, b, c, d, s₁, s₂, s₃, s₄] else none

/-! ## ALG-096, 097, 098: lexemes, notation, grammar -/

/-- A lexeme: its form, its motif, and the spans that link it to its denotation contexts. -/
def lexemeForm (motif : List String) : String := "_".intercalate motif

def checkLexeme (existing : List String) (form : String) (spans : List (String × Nat)) : Bool :=
  !spans.isEmpty && existing.all fun e => Language.Lexicon.skeleton e != Language.Lexicon.skeleton form

open Language.Notation in
/-- A notation table that round-trips every tree of the corpus under the reference parser and the second parser. -/
def roundTrips (secondParser : Table → List Token → Option Tree) (t : Table) (corpus : List Tree) : Bool :=
  corpus.all fun e => parse t (print t e) == some e && secondParser t (print t e) == some e

open Language.Notation in
def parens (t : Table) (corpus : List Tree) : Nat :=
  (corpus.map fun e => ((print t e).filter (· == .lparen)).length).sum

open Language.Notation in
@[gaimua_req "GM-ALG-109"]
theorem roundTrips_sound {sp : Table → List Token → Option Tree} {t : Table} {c : List Tree}
    (h : roundTrips sp t c = true) : ∀ e ∈ c, parse t (print t e) = some e ∧ sp t (print t e) = some e := by
  intro e he
  have := List.all_eq_true.mp h e he
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this

open Language.Grammar in
/-- Every example is formed at its expected sort under the package. -/
def formsExamples (pkg : Package) (examples : List (Term × String)) : Bool :=
  examples.all fun (t, s) => match sortOf pkg (termSize t + 1) [] t with
    | .ok s' => s' == s
    | .error _ => false

/-! ## ALG-105, 106, 107: covers, obstructions, descent plans -/

def covers (region : List Nat) (patches : List (String × List Nat)) (chosen : List String) : Bool :=
  chosen.all (fun c => (patches.lookup c).any fun ps => ps.all region.contains) &&
  region.all fun x => chosen.any fun c => (patches.lookup c).any (·.contains x)

@[gaimua_req "GM-ALG-109"]
theorem covers_sound {r : List Nat} {ps : List (String × List Nat)} {ch : List String} (h : covers r ps ch = true) :
    ∀ x ∈ r, ∃ c ∈ ch, ∃ s, ps.lookup c = some s ∧ x ∈ s := by
  simp only [covers, Bool.and_eq_true, List.all_eq_true] at h
  intro x hx
  obtain ⟨c, hc, hs⟩ := List.any_eq_true.mp (h.2 x hx)
  cases hl : ps.lookup c with
  | none => simp [hl] at hs
  | some s => exact ⟨c, hc, s, hl, by simpa [hl, List.contains_iff_mem] using hs⟩

/-- A local section: a patch and its values at its points. -/
abbrev Section := String × List (Nat × Nat)

/-- A disagreement on an overlap: a point of both patches where the two sections take different values. -/
def disagreement (ss : List Section) (i j : String) (x : Nat) : Bool :=
  match ss.lookup i, ss.lookup j with
  | some a, some b => match a.lookup x, b.lookup x with
    | some u, some v => u != v
    | _, _ => false
  | _, _ => false

def disagreements (ss : List Section) : List (String × String × Nat) :=
  ss.flatMap fun (i, a) => ss.flatMap fun (j, _) =>
    if i < j then (a.map (·.1)).filterMap fun x => if disagreement ss i j x then some (i, j, x) else none else []

@[gaimua_req "GM-ALG-119"]
theorem disagreement_sound {ss : List Section} {i j : String} {x : Nat} (h : disagreement ss i j x = true) :
    ∃ a b u v, ss.lookup i = some a ∧ ss.lookup j = some b ∧ a.lookup x = some u ∧ b.lookup x = some v ∧ u ≠ v := by
  unfold disagreement at h
  split at h
  · rename_i a b ha hb
    split at h
    · rename_i u v hu hv; exact ⟨a, b, u, v, ha, hb, hu, hv, by simpa using h⟩
    · cases h
  · cases h

/-- A descent plan: nodes with ranks and dependencies. -/
structure PlanNode where
  id : String
  rank : Nat
  deps : List String
  deriving DecidableEq, Repr

def overlap (a b : List Nat) : List Nat := a.filter b.contains

/-- The faces a descent plan must schedule: every non-empty double and triple overlap (indices increasing,
CANON-013). -/
def requiredFaces (patches : List (String × List Nat)) : List String :=
  let ids := (patches.map (·.1)).mergeSort (· ≤ ·)
  let pts (i : String) := (patches.lookup i).getD []
  let pairs := ids.flatMap fun i => ids.filterMap fun j =>
    if i < j && !(overlap (pts i) (pts j)).isEmpty then some s!"pair:{i}:{j}" else none
  let triples := ids.flatMap fun i => ids.flatMap fun j => ids.filterMap fun k =>
    if i < j && j < k && !(overlap (overlap (pts i) (pts j)) (pts k)).isEmpty then some s!"triple:{i}:{j}:{k}" else none
  pairs ++ triples

def checkPlan (patches : List (String × List Nat)) (plan : List PlanNode) : Bool :=
  let rankOf (i : String) := (plan.find? (·.id == i)).map (·.rank)
  (requiredFaces patches).all (fun f => plan.any (·.id == f)) &&
  plan.all fun n => n.deps.all fun d => (rankOf d).any (· < n.rank)

/-- A checked plan's dependencies strictly lower the rank: the plan is a DAG. -/
@[gaimua_req "GM-ALG-120"]
theorem checkPlan_dag {ps : List (String × List Nat)} {plan : List PlanNode} (h : checkPlan ps plan = true) :
    ∀ n ∈ plan, ∀ d ∈ n.deps, ∃ m, (plan.find? (·.id == d)).map (·.rank) = some m ∧ m < n.rank := by
  simp only [checkPlan, Bool.and_eq_true, List.all_eq_true] at h
  intro n hn d hd
  have := h.2 n hn d hd
  cases hf : (plan.find? (·.id == d)).map (·.rank) with
  | none => simp [hf] at this
  | some m => exact ⟨m, rfl, by simpa [hf] using this⟩

end GaiMua.Contracts.Search
