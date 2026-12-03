module

public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import GaiMua.Core.Math.AlignSite

/-!
# Alignment of the sheaf verdict of Chapter 12 with Mathlib (D31, M2.5-4)

A presheaf the checker accepts (`Site.validatePresheaf`) is a Mathlib functor `(Ob S h)ᵒᵖ ⥤ Type` (`toFunctor`):
its sections at `u` are the declared ones, and restriction along `v ≤ u` is the declared table. **When the sieve
criterion returns `Sheaf`, the functor satisfies Mathlib's `Presieve.IsSheafFor` for every declared covering sieve**
(`isSheafFor_of_verdict`): every compatible family of elements has exactly one amalgamation. The kernel service
does not import this module (H6).
-/

@[expose] public section

namespace GaiMua.Site.Align

open CategoryTheory Opposite GaiMua.Finite

variable {S : FinSite} {h : validateSieves S = .ok ()} {X : Presheaf}

theorem presheaf_total (hX : validatePresheaf S.poset X = .ok ()) {u v x : Nat} (hu : u ∈ S.poset.objects)
    (hv : v ∈ S.poset.down u) (hx : x ∈ X.F u) : ∃ y, X.map? u v x = some y ∧ y ∈ X.F v := by
  unfold validatePresheaf at hX
  obtain ⟨-, hX⟩ := need_bind_ok hX
  obtain ⟨-, hX⟩ := need_bind_ok hX
  obtain ⟨ht, -⟩ := need_bind_ok hX
  simp only [List.all_eq_true] at ht
  have := ht u hu v hv x hx
  revert this
  cases X.map? u v x with
  | none => simp
  | some y => simp only [Option.any_some, List.contains_iff_mem]; exact fun hy => ⟨y, rfl, hy⟩

theorem down_of_le {u v : Ob S h} (f : v ⟶ u) : v.val ∈ S.poset.down u.val :=
  mem_down.mpr ⟨v.mem, leOfHom f⟩

/-- The restriction of a declared section along `v ≤ u`. -/
noncomputable def restrict (hX : validatePresheaf S.poset X = .ok ()) {u v : Ob S h} (f : v ⟶ u)
    (x : {x // x ∈ X.F u.val}) : {y // y ∈ X.F v.val} :=
  ⟨Classical.choose (presheaf_total hX u.mem (down_of_le f) x.2),
    (Classical.choose_spec (presheaf_total hX u.mem (down_of_le f) x.2)).2⟩

theorem restrict_spec (hX : validatePresheaf S.poset X = .ok ()) {u v : Ob S h} (f : v ⟶ u)
    (x : {x // x ∈ X.F u.val}) : X.map? u.val v.val x.1 = some (restrict hX f x).1 :=
  (Classical.choose_spec (presheaf_total hX u.mem (down_of_le f) x.2)).1

/-- **A presheaf the checker accepts is a Mathlib functor.** -/
@[gaimua_req "GM-ALG-041"]
noncomputable def toFunctor (hX : validatePresheaf S.poset X = .ok ()) : (Ob S h)ᵒᵖ ⥤ Type where
  obj u := {x // x ∈ X.F u.unop.val}
  map f := TypeCat.ofHom (restrict hX f.unop)
  map_id u := by
    ext x
    show (restrict hX (𝟙 u.unop) x).1 = x.1
    have h1 := restrict_spec hX (𝟙 u.unop) x
    have h2 := (validatePresheaf_sound S.poset X hX).1 u.unop.val u.unop.mem x.1 x.2
    rw [h2] at h1
    exact (Option.some.inj h1).symm
  map_comp {u v w} f g := by
    ext x
    show (restrict hX (g.unop ≫ f.unop) x).1 = (restrict hX g.unop (restrict hX f.unop x)).1
    have hc := (validatePresheaf_sound S.poset X hX).2 u.unop.val u.unop.mem v.unop.val (down_of_le f.unop)
      w.unop.val (down_of_le g.unop) x.1 x.2
    rw [restrict_spec hX f.unop x, Option.bind_some, restrict_spec hX g.unop (restrict hX f.unop x),
      restrict_spec hX (g.unop ≫ f.unop) x] at hc
    exact (Option.some.inj hc).symm

/-- The Mathlib sieve a generator list presents on `u`. -/
def sieveOf (u : Ob S h) (gens : List Nat) : Sieve u where
  arrows {v} _ := mem S.poset gens v.val = true
  downward_closed {v w} _ hf g := by
    simp only [mem, List.any_eq_true] at hf ⊢
    obtain ⟨a, ha, hle⟩ := hf
    exact ⟨a, ha, trans' h (leOfHom g) hle⟩

theorem mem_members {u : Nat} {gens : List Nat} {w : Nat} :
    w ∈ members S.poset .sieve u gens ↔ w ∈ S.poset.down u ∧ mem S.poset gens w = true := by
  simp [members, List.mem_filter]

theorem zip_map_self (g : Nat → Nat) : ∀ l : List Nat, l.zip (l.map g) = l.map fun w => (w, g w)
  | [] => rfl
  | a :: l => by simp [zip_map_self g l]

theorem isChoice_map (g : Nat → Nat) : ∀ l : List Nat, (∀ w ∈ l, g w ∈ X.F w) → IsChoice (l.map g) (l.map X.F)
  | [] => fun _ => trivial
  | a :: l => fun hl => ⟨hl a (by simp), isChoice_map g l fun w hw => hl w (by simp [hw])⟩

/-- **The sheaf verdict is Mathlib's sheaf condition.** When the sieve criterion returns `Sheaf`, every family of
elements over a declared covering sieve that is compatible in Mathlib's sense has exactly one amalgamation. -/
@[gaimua_req "GM-SIT-005"]
theorem isSheafFor_of_verdict (hX : validatePresheaf S.poset X = .ok ())
    (hv : (sheafVerdict S X .sieve).1 = .sheaf) (u : Ob S h) (gens : List Nat) (hg : gens ∈ S.coverings u.val) :
    Presieve.IsSheafFor (toFunctor hX) (sieveOf u gens).arrows := by
  classical
  intro x hx
  rw [Presieve.compatible_iff_sieveCompatible] at hx
  have key : ∀ {Y : Ob S h} (f1 f2 : Y ⟶ u) (h1 : (sieveOf u gens).arrows f1) (h2 : (sieveOf u gens).arrows f2),
      x f1 h1 = x f2 h2 := by
    intro Y f1 f2 h1 h2
    obtain rfl := Subsingleton.elim f1 f2
    rfl
  let ms := members S.poset .sieve u.val gens
  let val : Nat → Nat := fun w =>
    if hw : w ∈ S.poset.objects ∧ S.poset.leq w u.val = true ∧ mem S.poset gens w = true then
      (x (homOfLE (show (⟨w, hw.1⟩ : Ob S h) ≤ u from hw.2.1)) hw.2.2 : {y // y ∈ X.F w}).1
    else 0
  have hval : ∀ (Y : Ob S h) (f : Y ⟶ u) (hf : (sieveOf u gens).arrows f),
      val Y.val = (x f hf : {y // y ∈ X.F Y.val}).1 := by
    intro Y f hf
    have hw : Y.val ∈ S.poset.objects ∧ S.poset.leq Y.val u.val = true ∧ mem S.poset gens Y.val = true :=
      ⟨Y.mem, leOfHom f, hf⟩
    simp only [val, hw, and_self, ↓reduceDIte]
    exact congrArg Subtype.val (key _ f _ hf)
  have hin : ∀ w ∈ ms, ∃ (hw : w ∈ S.poset.objects) (hle : S.poset.leq w u.val = true),
      (sieveOf u gens).arrows (homOfLE (show (⟨w, hw⟩ : Ob S h) ≤ u from hle)) := by
    intro w hw
    obtain ⟨hd, hm⟩ := mem_members.mp hw
    exact ⟨(mem_down.mp hd).1, (mem_down.mp hd).2, hm⟩
  let t := ms.map val
  have hchoice : IsChoice t (ms.map X.F) := by
    apply isChoice_map
    intro w hw
    obtain ⟨hwo, hle, hf⟩ := hin w hw
    rw [hval ⟨w, hwo⟩ _ hf]
    exact (x _ hf).2
  have hmatch : matching S.poset X .sieve ms t = true := by
    simp only [matching, t, zip_map_self, List.all_map, List.all_eq_true, Function.comp_apply, Bool.or_eq_true,
      Bool.not_eq_true', beq_iff_eq]
    intro a ha b hb
    by_cases hba : S.poset.leq b a = true
    · right
      obtain ⟨hao, hau, hfa⟩ := hin a ha
      obtain ⟨hbo, hbu, hfb⟩ := hin b hb
      let A : Ob S h := ⟨a, hao⟩
      let B : Ob S h := ⟨b, hbo⟩
      let g : B ⟶ A := homOfLE hba
      have hc := hx (homOfLE (show A ≤ u from hau)) g hfa
      rw [hval A _ hfa, hval B _ hfb, ← key _ _ ((sieveOf u gens).downward_closed hfa g) hfb, hc]
      exact restrict_spec hX g _
    · left; simpa using hba
  have hone := sheafVerdict_sound S X .sieve hv u.val u.mem gens hg t hchoice hmatch
  obtain ⟨s0, hs0⟩ := List.length_eq_one_iff.mp hone
  have hs0mem : s0 ∈ amalgamations X u.val ms t := by rw [hs0]; simp
  simp only [amalgamations, List.mem_filter, t, zip_map_self, List.all_map, List.all_eq_true,
    Function.comp_apply, beq_iff_eq] at hs0mem
  obtain ⟨hs0F, hs0r⟩ := hs0mem
  refine ⟨⟨s0, hs0F⟩, ?_, ?_⟩
  · intro Y f hf
    apply Subtype.ext
    show (restrict hX f ⟨s0, hs0F⟩).1 = (x f hf : {y // y ∈ X.F Y.val}).1
    have hY : Y.val ∈ ms := mem_members.mpr ⟨down_of_le f, hf⟩
    have e1 := restrict_spec hX f ⟨s0, hs0F⟩
    rw [hs0r Y.val hY, hval Y f hf] at e1
    exact (Option.some.inj e1).symm
  · intro t' ht'
    apply Subtype.ext
    have hmem : t'.1 ∈ amalgamations X u.val ms t := by
      simp only [amalgamations, List.mem_filter, t, zip_map_self, List.all_map, List.all_eq_true,
        Function.comp_apply, beq_iff_eq]
      refine ⟨t'.2, fun w hw => ?_⟩
      obtain ⟨hwo, hle, hf⟩ := hin w hw
      have e1 := restrict_spec hX (homOfLE (show (⟨w, hwo⟩ : Ob S h) ≤ u from hle)) t'
      have e2 := ht' _ hf
      rw [hval ⟨w, hwo⟩ _ hf, ← e2]
      exact e1
    rw [hs0] at hmem
    simpa using hmem

end GaiMua.Site.Align
