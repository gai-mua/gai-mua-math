module

public import GaiMua.Core.Universe.Boundary
public import GaiMua.Core.Math.Category

/-!
# Problem 6: a verified encoding of limits and colimits over composition tables

[S01, Vol. III, §18.5, p. 8307] and §21.16 item 8, p. 8370: “A solver that returns a satisfying assignment only proves
satisfiability of the encoded finite constraints if the encoding and certificate are independently checked.” This
module gives the encoding, proves it correct, and gives the checker of solver certificates in ring R1.

**Setting.** `C` is a finite category given by its composition table (`Category.FinCat`, validated by
`Category.validate`). A finite diagram in `C` is a list of nodes (node `i` is the object `F i`) and a list of edges
`(i, j, a)` with `a : F i → F j`; a diagram indexed by a finite category is presented by all its arrows' images, and
its cones are exactly the cones over these edges. A cone with apex `X` is a list of legs `λᵢ : X → F i` with
`a ∘ λᵢ = λⱼ` for every edge (`coneB`); an arrow `u : X → L` mediates from `(X, λ)` to `(L, π)` when `πᵢ ∘ u = λᵢ`
for every node (`mediatingB`). `IsLimit` is the universal property, stated with its quantifiers: `(L, π)` is a cone,
and every cone `(X, λ)` has exactly one mediating arrow.

**The encoding.** For a competitor `(X, λ)` the encoded constraints are atoms over one variable `u` ranging over the
arrows of `C` — source `X`, target `L`, the arity, and one composite equation per leg (`encode`). The universal
property is the conjunction, over the competitor cones, of an existence obligation (a satisfying `u`) and a uniqueness
obligation (no second one), kept apart as the source requires.

**The theorems.**
* `encode_correct`: an arrow satisfies the encoded constraints exactly when it is a mediating morphism, so the
  solutions (`solutions`, a list without repetition, `solutions_nodup`) are in bijection with the mediating morphisms
  (`mem_solutions`).
* `mem_cones`: the competitor cones the checker enumerates are exactly the cones of `C` over the diagram.
* `uniqueness_complete`, `uniqueness_sound`: the uniqueness check (one solution) holds exactly when the mediating
  morphism is unique.
* `isLimitB_iff`: the decision procedure decides `IsLimit`.
* `checkLimit_sound`: a solver certificate accepted by the checker establishes `IsLimit`; the checker re-derives the
  competitor cones itself, verifies each witness against the encoding, and runs the uniqueness check.
* `checkRefutation_sound`: an accepted refutation (a competitor with no or with two mediating arrows) establishes
  that the cone is not a limit.
* Colimits are limits in the opposite category (`FinCat.op`): `op_cone` and `op_mediating` show that the conditions
  read in `C.op` are the cocone and comediating conditions in `C`, so every theorem above holds for colimits.
-/

@[expose] public section

namespace GaiMua.Universe.Limits

open Category Category.FinCat Identity Universe

/-- A finite diagram in `C`: node `i` is the object `nodes[i]`, and an edge `(i, j, a)` is the arrow `a : F i → F j`. -/
structure Diagram where
  nodes : List Nat
  edges : List (Nat × Nat × Nat)
  deriving DecidableEq, Repr

variable (C : FinCat) (D : Diagram)

/-- `l : X → o`. -/
def legOk (X o l : Nat) : Bool := (C.arrow? l).any fun a => a.src == X && a.tgt == o

/-- The legs, aligned with the nodes. -/
def legsOk (X : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | l :: ls, o :: os => legOk C X o l && legsOk X ls os
  | _, _ => false

/-- `(X, λ)` is a cone over the diagram. -/
def coneB (X : Nat) (ls : List Nat) : Bool :=
  legsOk C X ls D.nodes && D.edges.all fun (i, j, a) =>
    match ls[i]?, ls[j]? with
    | some li, some lj => C.comp? a li == some lj
    | _, _ => false

/-- `u : X → L` with `πᵢ ∘ u = λᵢ` for every node. -/
def mediatingB (L : Nat) (π : List Nat) (X : Nat) (ls : List Nat) (u : Nat) : Bool :=
  (C.arrow? u).any (fun a => a.src == X && a.tgt == L) && π.length == ls.length &&
    (π.zip ls).all fun (p, l) => C.comp? p u == some l

/-- The universal property of a limit, with its quantifiers. -/
def IsLimit (L : Nat) (π : List Nat) : Prop :=
  L ∈ C.objects ∧ coneB C D L π = true ∧
    ∀ X ∈ C.objects, ∀ ls, coneB C D X ls = true →
      ∃ u, mediatingB C L π X ls u = true ∧ ∀ u', mediatingB C L π X ls u' = true → u' = u

/-! ## The encoding -/

/-- An atomic constraint on the variable `u`, an arrow of `C`. -/
inductive Atom where
  | src (x : Nat)
  | tgt (y : Nat)
  | arity (m n : Nat)
  | comp (p l : Nat)
  deriving DecidableEq, Repr

def Atom.sat (u : Nat) : Atom → Bool
  | .src x => (C.arrow? u).any (·.src == x)
  | .tgt y => (C.arrow? u).any (·.tgt == y)
  | .arity m n => m == n
  | .comp p l => C.comp? p u == some l

/-- The constraints whose solutions are the mediating arrows from `(X, λ)` to `(L, π)`. -/
def encode (L : Nat) (π : List Nat) (X : Nat) (ls : List Nat) : List Atom :=
  [.src X, .tgt L, .arity π.length ls.length] ++ (π.zip ls).map fun (p, l) => .comp p l

/-- An arrow satisfies the encoded constraints exactly when it is a mediating morphism. -/
@[gaimua_req "GM-MUE-022" "GM-MUE-023"]
theorem encode_correct (L : Nat) (π : List Nat) (X : Nat) (ls : List Nat) (u : Nat) :
    (encode L π X ls).all (Atom.sat C u) = mediatingB C L π X ls u := by
  unfold encode mediatingB
  simp only [List.all_append, List.all_cons, List.all_nil, List.all_map, Atom.sat, Bool.and_true]
  cases C.arrow? u with
  | none => simp
  | some a =>
    simp only [Option.any_some]
    have : (fun x : Nat × Nat => Atom.sat C u (Atom.comp x.1 x.2)) = (fun x => C.comp? x.1 u == some x.2) := rfl
    cases (a.src == X) <;> cases (a.tgt == L) <;> simp [Function.comp_def, Atom.sat]

def arrowIds : List Nat := C.arrows.map (·.id)

/-- The solutions of the encoding among the arrows of `C`. -/
def solutions (L : Nat) (π : List Nat) (X : Nat) (ls : List Nat) : List Nat :=
  (arrowIds C).filter fun u => (encode L π X ls).all (Atom.sat C u)

theorem arrow?_mem {u : Nat} {a : Arrow} (h : C.arrow? u = some a) : a ∈ C.arrows ∧ a.id = u := by
  unfold arrow? at h
  have := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using this⟩

theorem mediating_mem {L : Nat} {π : List Nat} {X : Nat} {ls : List Nat} {u : Nat}
    (h : mediatingB C L π X ls u = true) : u ∈ arrowIds C := by
  unfold mediatingB at h
  simp only [Bool.and_eq_true] at h
  cases ha : C.arrow? u with
  | none => simp [ha] at h
  | some a =>
    obtain ⟨hm, hid⟩ := arrow?_mem C ha
    exact List.mem_map.mpr ⟨a, hm, hid⟩

/-- The solutions are exactly the mediating morphisms. -/
@[gaimua_req "GM-MUE-022" "GM-MUE-023"]
theorem mem_solutions (L : Nat) (π : List Nat) (X : Nat) (ls : List Nat) (u : Nat) :
    u ∈ solutions C L π X ls ↔ mediatingB C L π X ls u = true := by
  unfold solutions
  rw [List.mem_filter, encode_correct]
  exact ⟨fun h => h.2, fun h => ⟨mediating_mem C h, h⟩⟩

/-- With the arrows named once (as `Category.validate` checks), each mediating morphism is one solution. -/
@[gaimua_req "GM-MUE-022" "GM-MUE-023"]
theorem solutions_nodup (L : Nat) (π : List Nat) (X : Nat) (ls : List Nat) (hd : (arrowIds C).Nodup) :
    (solutions C L π X ls).Nodup :=
  hd.filter _

/-! ## The competitor cones -/

/-- All lists choosing one element from each list. -/
def prodLists {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | l :: ls => l.flatMap fun x => (prodLists ls).map (x :: ·)

/-- The arrows `X → o`, by identifier. -/
def homIds (X o : Nat) : List Nat := (C.hom X o).map (·.id)

def legChoices (X : Nat) : List (List Nat) := prodLists (D.nodes.map (homIds C X))

/-- The competitor cones, enumerated: every object as apex, every choice of legs, filtered by the cone condition. -/
def cones : List (Nat × List Nat) :=
  C.objects.flatMap fun X => ((legChoices C D X).filter (coneB C D X)).map (X, ·)

theorem legOk_mem {X o l : Nat} (h : legOk C X o l = true) : l ∈ homIds C X o := by
  unfold legOk at h
  cases ha : C.arrow? l with
  | none => simp [ha] at h
  | some a =>
    simp only [ha, Option.any_some, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hm, hid⟩ := arrow?_mem C ha
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨hm, by simp [h.1, h.2]⟩, hid⟩

theorem legsOk_mem (X : Nat) : ∀ (ls os : List Nat), legsOk C X ls os = true → ls ∈ prodLists (os.map (homIds C X))
  | [], [], _ => by simp [prodLists]
  | l :: ls, o :: os, h => by
    simp only [legsOk, Bool.and_eq_true] at h
    simp only [List.map_cons, prodLists, List.mem_flatMap, List.mem_map]
    exact ⟨l, legOk_mem C h.1, ls, legsOk_mem X ls os h.2, rfl⟩
  | [], _ :: _, h => by simp [legsOk] at h
  | _ :: _, [], h => by simp [legsOk] at h

/-- The enumeration is complete and exact: its members are the cones of `C` over the diagram. -/
@[gaimua_req "GM-MUE-022" "GM-MUE-023"]
theorem mem_cones (X : Nat) (ls : List Nat) : (X, ls) ∈ cones C D ↔ X ∈ C.objects ∧ coneB C D X ls = true := by
  unfold cones
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨Y, hY, l, ⟨_, hc⟩, rfl, rfl⟩
    exact ⟨hY, hc⟩
  · rintro ⟨hX, hc⟩
    refine ⟨X, hX, ls, ⟨?_, hc⟩, rfl, rfl⟩
    unfold coneB at hc
    simp only [Bool.and_eq_true] at hc
    exact legsOk_mem C X ls D.nodes hc.1

/-! ## Existence, uniqueness and the decision -/

theorem length_one_of {l : List Nat} {u : Nat} (hd : l.Nodup) (hu : u ∈ l) (hall : ∀ x ∈ l, x = u) : l.length = 1 := by
  match l, hd with
  | [], _ => simp at hu
  | [x], _ => rfl
  | x :: y :: r, hd =>
    have hx := hall x List.mem_cons_self
    have hy := hall y (List.mem_cons_of_mem _ List.mem_cons_self)
    exact absurd (List.mem_cons_self) ((List.nodup_cons.mp hd).1 ∘ (hx ▸ hy ▸ ·))

/-- The uniqueness check is complete: a unique mediating morphism gives exactly one solution. -/
@[gaimua_req "GM-MUE-023"]
theorem uniqueness_complete (L : Nat) (π : List Nat) (X : Nat) (ls : List Nat) (hd : (arrowIds C).Nodup)
    (h : ∃ u, mediatingB C L π X ls u = true ∧ ∀ u', mediatingB C L π X ls u' = true → u' = u) :
    (solutions C L π X ls).length = 1 := by
  obtain ⟨u, hu, huniq⟩ := h
  exact length_one_of (solutions_nodup C L π X ls hd) ((mem_solutions C L π X ls u).mpr hu)
    fun x hx => huniq x ((mem_solutions C L π X ls x).mp hx)

/-- The uniqueness check is sound: one solution is a unique mediating morphism. -/
@[gaimua_req "GM-MUE-023"]
theorem uniqueness_sound (L : Nat) (π : List Nat) (X : Nat) (ls : List Nat)
    (h : (solutions C L π X ls).length = 1) :
    ∃ u, mediatingB C L π X ls u = true ∧ ∀ u', mediatingB C L π X ls u' = true → u' = u := by
  match hs : solutions C L π X ls, h with
  | [u], _ =>
    refine ⟨u, (mem_solutions C L π X ls u).mp (hs ▸ List.mem_singleton_self u), fun u' hu' => ?_⟩
    have := (mem_solutions C L π X ls u').mpr hu'
    rw [hs] at this
    simpa using this

/-- The decision: `(L, π)` is a cone, and every competitor cone has exactly one solution. -/
def isLimitB (L : Nat) (π : List Nat) : Bool :=
  C.objects.contains L && coneB C D L π &&
    (cones C D).all fun (X, ls) => (solutions C L π X ls).length == 1

/-- The decision procedure decides the universal property. -/
@[gaimua_req "GM-MUE-022" "GM-MUE-023"]
theorem isLimitB_iff (L : Nat) (π : List Nat) (hd : (arrowIds C).Nodup) :
    isLimitB C D L π = true ↔ IsLimit C D L π := by
  unfold isLimitB IsLimit
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hL, hc⟩, hall⟩
    exact ⟨hL, hc, fun X hX ls hcone => uniqueness_sound C L π X ls (hall (X, ls) ((mem_cones C D X ls).mpr ⟨hX, hcone⟩))⟩
  · rintro ⟨hL, hc, hall⟩
    refine ⟨⟨hL, hc⟩, fun ⟨X, ls⟩ hm => ?_⟩
    obtain ⟨hX, hcone⟩ := (mem_cones C D X ls).mp hm
    exact uniqueness_complete C L π X ls hd (hall X hX ls hcone)

/-! ## The checker of solver certificates (ring R1) -/

/-- A solver certificate: for each competitor cone, the mediating arrow the solver found. -/
abbrev Certificate := List ((Nat × List Nat) × Nat)

def liftR (r : Finite.R Unit) : J Unit := match r with
  | .ok () => .ok ()
  | .error (c, d) => refuse c "category" d

/-- Check a solver's limit certificate: the category is valid and names its arrows once, `(L, π)` is a cone, and for
every competitor cone the checker itself enumerates, the certificate's witness satisfies the encoding (existence) and
the encoding has no second solution (uniqueness). -/
@[gaimua_req "GM-MUE-023"]
def checkLimit (L : Nat) (π : List Nat) (cert : Certificate) : J Unit := do
  liftR (Category.validate C)
  req (decide (arrowIds C).Nodup) "F-CAT-UNTYPED-GRAPH" "arrows" "the arrows are named once"
  req (C.objects.contains L && coneB C D L π) "F-MUF-WITNESS-AS-UNIVERSAL" "cone" "(L, π) is not a cone over the diagram"
  (cones C D).forM fun (X, ls) => do
    match cert.lookup (X, ls) with
    | none => refuse "F-MUF-WITNESS-AS-UNIVERSAL" "existence" s!"no mediating arrow is given for the cone with apex {X}"
    | some u =>
      req ((encode L π X ls).all (Atom.sat C u)) "F-MUF-WITNESS-AS-UNIVERSAL" "existence"
        s!"{u} does not satisfy the encoded constraints of the cone with apex {X}"
      req ((solutions C L π X ls).length == 1) "F-MUF-WITNESS-AS-UNIVERSAL" "uniqueness"
        s!"the cone with apex {X} has a second mediating arrow"

/-- An accepted certificate establishes the universal property. -/
@[gaimua_req "GM-MUE-023"]
theorem checkLimit_sound (L : Nat) (π : List Nat) (cert : Certificate) (h : checkLimit C D L π cert = .ok ()) :
    IsLimit C D L π := by
  unfold checkLimit at h
  cases hv : liftR (Category.validate C) with
  | error e => rw [hv] at h; cases h
  | ok u =>
    rw [hv] at h
    simp only [bind, Except.bind] at h
    obtain ⟨hd, h⟩ := req_bind_ok h
    obtain ⟨hc, h⟩ := req_bind_ok h
    have hd : (arrowIds C).Nodup := of_decide_eq_true hd
    refine (isLimitB_iff C D L π hd).mp ?_
    unfold isLimitB
    simp only [hc, Bool.true_and, List.all_eq_true, beq_iff_eq]
    intro ⟨X, ls⟩ hm
    have := forM_ok _ _ h (X, ls) hm
    simp only at this
    split at this
    · simp [refuse] at this
    · simpa using req_ok (req_bind_ok this).2

/-- A refutation: a competitor cone with no mediating arrow, or with two. -/
@[gaimua_req "GM-MUE-023"]
def checkRefutation (L : Nat) (π : List Nat) (X : Nat) (ls : List Nat) : J Unit := do
  liftR (Category.validate C)
  req (decide (arrowIds C).Nodup) "F-CAT-UNTYPED-GRAPH" "arrows" "the arrows are named once"
  req (C.objects.contains X && coneB C D X ls) "F-MUF-WITNESS-AS-UNIVERSAL" "competitor" "the competitor is not a cone"
  req ((solutions C L π X ls).length != 1) "F-MUF-WITNESS-AS-UNIVERSAL" "competitor"
    "the competitor has exactly one mediating arrow; it refutes nothing"

/-- An accepted refutation establishes that `(L, π)` is not a limit. -/
@[gaimua_req "GM-MUE-023"]
theorem checkRefutation_sound (L : Nat) (π : List Nat) (X : Nat) (ls : List Nat)
    (h : checkRefutation C D L π X ls = .ok ()) : ¬ IsLimit C D L π := by
  unfold checkRefutation at h
  cases hv : liftR (Category.validate C) with
  | error e => rw [hv] at h; cases h
  | ok u =>
    rw [hv] at h
    simp only [bind, Except.bind] at h
    obtain ⟨hd, h⟩ := req_bind_ok h
    obtain ⟨hc, h⟩ := req_bind_ok h
    have hn := req_ok h
    have hd : (arrowIds C).Nodup := of_decide_eq_true hd
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    intro hl
    have := uniqueness_complete C L π X ls hd (hl.2.2 X hc.1 ls hc.2)
    simp [this] at hn

/-! ## Colimits: limits in the opposite category -/

/-- The opposite category: arrows reversed, `g ∘ᵒᵖ f = f ∘ g`. -/
def FinCat.op (C : FinCat) : FinCat :=
  { C with arrows := C.arrows.map fun a => ⟨a.id, a.tgt, a.src⟩,
           composition := C.composition.map fun ((g, f), h) => ((f, g), h) }

def Diagram.op (D : Diagram) : Diagram := { D with edges := D.edges.map fun (i, j, a) => (j, i, a) }

theorem op_arrow? (C : FinCat) (u : Nat) : (FinCat.op C).arrow? u = (C.arrow? u).map fun a => ⟨a.id, a.tgt, a.src⟩ := by
  unfold FinCat.op arrow?
  simp only [List.find?_map]
  rfl

theorem lookup_swap (l : List ((Nat × Nat) × Nat)) (g f : Nat) :
    (l.map fun ((g, f), h) => ((f, g), h)).lookup (g, f) = l.lookup (f, g) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨⟨a, b⟩, h⟩ := e
    simp only [List.map_cons, List.lookup_cons]
    by_cases h1 : (b, a) = (g, f)
    · have h2 : (a, b) = (f, g) := by cases h1; rfl
      simp [h1, h2]
    · have h2 : ¬ (a, b) = (f, g) := fun e => h1 (by cases e; rfl)
      have e1 : ((g, f) == (b, a)) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => h1 e.symm
      have e2 : ((f, g) == (a, b)) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => h2 e.symm
      rw [e1, e2]
      exact ih

theorem op_comp? (C : FinCat) (g f : Nat) : (FinCat.op C).comp? g f = C.comp? f g := by
  unfold FinCat.op comp?
  exact lookup_swap _ g f

/-- `(X, λ)` is a cocone in `C`: legs `λᵢ : F i → X` with `λⱼ ∘ a = λᵢ` for every edge `(i, j, a)`. -/
def coconeB (X : Nat) (ls : List Nat) : Bool :=
  legsOk (FinCat.op C) X ls D.nodes && D.edges.all fun (i, j, a) =>
    match ls[i]?, ls[j]? with
    | some li, some lj => C.comp? lj a == some li
    | _, _ => false

/-- `u : L → X` with `u ∘ ιᵢ = λᵢ` for every node. -/
def comediatingB (L : Nat) (ι : List Nat) (X : Nat) (ls : List Nat) (u : Nat) : Bool :=
  (C.arrow? u).any (fun a => a.tgt == X && a.src == L) && ι.length == ls.length &&
    (ι.zip ls).all fun (p, l) => C.comp? u p == some l

/-- The legs of a cocone, read in `C`: `legOk` in `C.op` is `l : o → X` in `C`. -/
theorem op_legOk (X o l : Nat) : legOk (FinCat.op C) X o l = (C.arrow? l).any fun a => a.tgt == X && a.src == o := by
  unfold legOk
  rw [op_arrow?]
  cases C.arrow? l <;> rfl

/-- A cone over the opposite diagram in the opposite category is a cocone in `C`. -/
@[gaimua_req "GM-MUE-023"]
theorem op_cone (X : Nat) (ls : List Nat) : coneB (FinCat.op C) (Diagram.op D) X ls = coconeB C D X ls := by
  unfold coneB coconeB Diagram.op
  simp only [List.all_map]
  congr 1
  congr 1
  funext ⟨i, j, a⟩
  simp only [Function.comp_def]
  cases ls[j]? <;> cases ls[i]? <;> simp [op_comp?]

/-- A mediating arrow in the opposite category is a comediating arrow in `C`. -/
@[gaimua_req "GM-MUE-023"]
theorem op_mediating (L : Nat) (ι : List Nat) (X : Nat) (ls : List Nat) (u : Nat) :
    mediatingB (FinCat.op C) L ι X ls u = comediatingB C L ι X ls u := by
  unfold mediatingB comediatingB
  rw [op_arrow?]
  congr 1
  · cases C.arrow? u <;> rfl
  · congr 1
    funext ⟨p, l⟩
    simp [op_comp?]

/-- The universal property of a colimit: the limit property in the opposite category, whose conditions are the cocone
and comediating conditions in `C` (`op_cone`, `op_mediating`). -/
def IsColimit (L : Nat) (ι : List Nat) : Prop := IsLimit (FinCat.op C) (Diagram.op D) L ι

/-- Stated in `C`: `(L, ι)` is a cocone, and every cocone has exactly one comediating arrow. -/
@[gaimua_req "GM-MUE-023"]
theorem isColimit_iff (L : Nat) (ι : List Nat) :
    IsColimit C D L ι ↔ L ∈ C.objects ∧ coconeB C D L ι = true ∧
      ∀ X ∈ C.objects, ∀ ls, coconeB C D X ls = true →
        ∃ u, comediatingB C L ι X ls u = true ∧ ∀ u', comediatingB C L ι X ls u' = true → u' = u := by
  unfold IsColimit IsLimit
  simp only [op_cone, op_mediating]
  rfl

end GaiMua.Universe.Limits
