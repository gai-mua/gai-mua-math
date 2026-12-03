module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Data.List.Nodup
public import GaiMua.Core.Math.Category

/-!
# Alignment of the finite-category fragment with Mathlib (D31, M2.5-4)

The checker of Chapter 10 decides, on an explicit presentation, a list of Boolean conditions (`Category.validate`).
This module states what those conditions mean in Mathlib's terms: **a presentation the checker accepts is a
category in the sense of `CategoryTheory.Category`**, with the declared arrows as its morphisms and the declared table
as its composition (`toCategory`, `comp_eq`, `id_eq`). The kernel service does not import this module (H6); it is
built and audited with the library.

Mathlib writes `f ≫ g` for "first `f`, then `g`"; the table maps `(g, f)` to `g ∘ f`, so `f ≫ g` is the arrow the
table assigns to `(g.id, f.id)`.
-/

@[expose] public section

namespace GaiMua.Category.Align

open CategoryTheory FinCat Finite

variable (c : FinCat)

/-- The objects of a presentation, as a type. -/
abbrev Obj : Type := {x : Nat // x ∈ c.objects}

/-- The morphisms from `x` to `y`: the declared arrows with that domain and codomain. -/
abbrev Mor (x y : Obj c) : Type := {a : Arrow // a ∈ c.arrows ∧ a.src = x.1 ∧ a.tgt = y.1}

variable {c}

theorem validate_distinct (h : validate c = .ok ()) : c.distinct = true := by
  unfold validate at h
  obtain ⟨-, h⟩ := need_bind_ok h
  exact (need_bind_ok h).1

theorem ids_nodup (h : validate c = .ok ()) : (c.arrows.map (·.id)).Nodup := by
  have := validate_distinct h
  simp only [distinct, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.2

/-- Two declared arrows with one identifier are one arrow. -/
theorem arrow_ext (h : validate c = .ok ()) {a b : Arrow} (ha : a ∈ c.arrows) (hb : b ∈ c.arrows)
    (e : a.id = b.id) : a = b :=
  List.inj_on_of_nodup_map (ids_nodup h) ha hb e

theorem arrow?_some {k : Nat} {a : Arrow} (h : c.arrow? k = some a) : a ∈ c.arrows ∧ a.id = k := by
  unfold arrow? at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-! ## Identities and composites, as the table gives them -/

theorem units (h : validate c = .ok ()) (x : Obj c) :
    ∃ i a, c.ident? x.1 = some i ∧ c.arrow? i = some a ∧ a.src = x.1 ∧ a.tgt = x.1 := by
  have hu := (validate_sound c h).2.1
  simp only [unitsPresent, List.all_eq_true] at hu
  have := hu x.1 x.2
  cases hi : c.ident? x.1 with
  | none => rw [hi] at this; simp at this
  | some i =>
    rw [hi] at this
    simp only at this
    cases ha : c.arrow? i with
    | none => rw [ha] at this; simp at this
    | some a =>
      rw [ha] at this
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at this
      exact ⟨i, a, rfl, ha, this.1, this.2⟩

theorem composites (h : validate c = .ok ()) {x y z : Obj c} (f : Mor c x y) (g : Mor c y z) :
    ∃ k a, c.comp? g.1.id f.1.id = some k ∧ c.arrow? k = some a ∧ a.src = f.1.src ∧ a.tgt = g.1.tgt :=
  total_sound c (validate_sound c h).2.2.1 f.1 f.2.1 g.1 g.2.1 (by rw [f.2.2.2, g.2.2.1])

/-- The identity of `x`: the arrow the presentation declares for it. -/
noncomputable def idMor (h : validate c = .ok ()) (x : Obj c) : Mor c x x :=
  let a := Classical.choose (Classical.choose_spec (units h x))
  have ha := Classical.choose_spec (Classical.choose_spec (units h x))
  ⟨a, (arrow?_some ha.2.1).1, ha.2.2.1, ha.2.2.2⟩

/-- The composite of `f` then `g`: the arrow the table assigns to `(g, f)`. -/
noncomputable def compMor (h : validate c = .ok ()) {x y z : Obj c} (f : Mor c x y) (g : Mor c y z) : Mor c x z :=
  let a := Classical.choose (Classical.choose_spec (composites h f g))
  have ha := Classical.choose_spec (Classical.choose_spec (composites h f g))
  ⟨a, (arrow?_some ha.2.1).1, by rw [ha.2.2.1, f.2.2.1], by rw [ha.2.2.2, g.2.2.2]⟩

theorem idMor_spec (h : validate c = .ok ()) (x : Obj c) : c.ident? x.1 = some (idMor h x).1.id := by
  have ha := Classical.choose_spec (Classical.choose_spec (units h x))
  rw [ha.1]
  exact congrArg some (arrow?_some ha.2.1).2.symm

theorem compMor_spec (h : validate c = .ok ()) {x y z : Obj c} (f : Mor c x y) (g : Mor c y z) :
    c.comp? g.1.id f.1.id = some (compMor h f g).1.id := by
  have ha := Classical.choose_spec (Classical.choose_spec (composites h f g))
  rw [ha.1]
  exact congrArg some (arrow?_some ha.2.1).2.symm

/-- A morphism of the presentation is determined by the identifier of its arrow. -/
theorem mor_ext (h : validate c = .ok ()) {x y : Obj c} {f g : Mor c x y} (e : f.1.id = g.1.id) : f = g :=
  Subtype.ext (arrow_ext h f.2.1 g.2.1 e)

/-! ## The category -/

/-- **A presentation the checker accepts is a Mathlib category**, with its declared arrows as morphisms, its declared
identities, and its table as composition. -/
@[gaimua_req "GM-MTH-010", instance_reducible]
noncomputable def toCategory (h : validate c = .ok ()) : Category.{0} (Obj c) where
  Hom x y := Mor c x y
  id x := idMor h x
  comp f g := compMor h f g
  id_comp := by
    intro x y f
    apply mor_ext h
    have hu := (unital_sound c (validate_sound c h).2.2.2.2.1 f.1 f.2.1).1
    obtain ⟨i, hi, he⟩ := hu
    have hx : c.ident? x.1 = some i := by rw [← f.2.2.1]; exact hi
    have := compMor_spec h (idMor h x) f
    rw [idMor_spec h x] at hx
    cases hx
    rw [he] at this
    exact (Option.some.inj this).symm
  comp_id := by
    intro x y f
    apply mor_ext h
    have hu := (unital_sound c (validate_sound c h).2.2.2.2.1 f.1 f.2.1).2
    obtain ⟨i, hi, he⟩ := hu
    have hy : c.ident? y.1 = some i := by rw [← f.2.2.2]; exact hi
    have := compMor_spec h f (idMor h y)
    rw [idMor_spec h y] at hy
    cases hy
    rw [he] at this
    exact (Option.some.inj this).symm
  assoc := by
    intro w x y z f g k
    apply mor_ext h
    have ha := associative_sound c (validate_sound c h).2.2.2.2.2 f.1 f.2.1 g.1 g.2.1 k.1 k.2.1
      (by rw [f.2.2.2, g.2.2.1]) (by rw [g.2.2.2, k.2.2.1])
    rw [compMor_spec h f g, compMor_spec h g k] at ha
    simp only [Option.bind_some] at ha
    rw [compMor_spec h (compMor h f g) k, compMor_spec h f (compMor h g k)] at ha
    exact Option.some.inj ha

/-- In that category, composition is the table: `f ≫ g` is the arrow assigned to `(g, f)`. -/
@[gaimua_req "GM-MTH-010"]
theorem comp_eq (h : validate c = .ok ()) {x y z : Obj c} (f : Mor c x y) (g : Mor c y z) :
    c.comp? g.1.id f.1.id = some (@CategoryStruct.comp _ (toCategory h).toCategoryStruct x y z f g).1.id :=
  compMor_spec h f g

/-- In that category, the identity of `x` is the arrow the presentation declares for `x`. -/
@[gaimua_req "GM-MTH-010"]
theorem id_eq (h : validate c = .ok ()) (x : Obj c) :
    c.ident? x.1 = some (@CategoryStruct.id _ (toCategory h).toCategoryStruct x).1.id :=
  idMor_spec h x

end GaiMua.Category.Align
