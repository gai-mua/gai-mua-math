module

public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.Category.Preorder
public import GaiMua.Core.Math.Site

/-!
# Alignment of the finite sites of Chapter 12 with Mathlib (D31, M2.5-4)

The checker of Chapter 12 decides the three axioms of a site on a finite poset, presented by covering sieves given
by generators (`Site.validateSieves`). This module states what an accepted site is in Mathlib's terms: **its covering
sieves form a `CategoryTheory.GrothendieckTopology` on the poset, seen as a category** (`toTopology`). A Mathlib sieve
on `u` covers exactly when the list of its members presents one of the declared covering sieves (`covers_iff`).
The checker's maximality, pullback stability and local character are, through `mem_pullback` and `mem_gens`, Mathlib's
`top_mem'`, `pullback_stable'` and `transitive'`. The kernel service does not import this module (H6).
-/

@[expose] public section

namespace GaiMua.Site.Align

open CategoryTheory GaiMua.Finite

/-- The objects of an accepted site. -/
structure Ob (S : FinSite) (_h : validateSieves S = .ok ()) where
  val : Nat
  mem : val ∈ S.poset.objects

variable {S : FinSite} {h : validateSieves S = .ok ()}

theorem poset_ok (h : validateSieves S = .ok ()) : validatePoset S.poset = .ok () := by
  unfold validateSieves at h
  obtain ⟨u, h1, -⟩ := bind_ok h
  cases u; exact h1

theorem poset_sound (h : validateSieves S = .ok ()) :
    (∀ x ∈ S.poset.objects, S.poset.leq x x = true) ∧
      (∀ a b, S.poset.leq a b = true → S.poset.leq b a = true → a = b) ∧
      (∀ a b c, S.poset.leq a b = true → S.poset.leq b c = true → S.poset.leq a c = true) :=
  validatePoset_sound S.poset (poset_ok h)

instance : Preorder (Ob S h) where
  le a b := S.poset.leq a.val b.val = true
  le_refl a := (poset_sound h).1 a.val a.mem
  le_trans a b c := (poset_sound h).2.2 a.val b.val c.val

theorem le_def (a b : Ob S h) : a ≤ b ↔ S.poset.leq a.val b.val = true := Iff.rfl

theorem trans' (h : validateSieves S = .ok ()) {a b c : Nat} (h1 : S.poset.leq a b = true)
    (h2 : S.poset.leq b c = true) : S.poset.leq a c = true := (poset_sound h).2.2 a b c h1 h2

theorem mem_down {P : Poset} {u w : Nat} : w ∈ P.down u ↔ w ∈ P.objects ∧ P.leq w u = true := by
  simp [Poset.down]

/-! ## Meets and pullbacks -/

theorem meet_spec {P : Poset} {a b m : Nat} (hm : P.meet? a b = some m) :
    m ∈ P.objects ∧ P.leq m a = true ∧ P.leq m b = true ∧
      ∀ w ∈ P.objects, P.leq w a = true → P.leq w b = true → P.leq w m = true := by
  unfold Poset.meet? at hm
  have hmem := List.mem_of_find?_eq_some hm
  have hs := List.find?_some hm
  simp only [Poset.isMeet, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff] at hs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs
  refine ⟨hmem, h1, h2, fun w hw ha hb => ?_⟩
  rcases h3 w hw with (e | e) | e <;> simp_all

theorem has_meet (h : validateSieves S = .ok ()) {a b : Nat} (ha : a ∈ S.poset.objects)
    (hb : b ∈ S.poset.objects) : ∃ m, S.poset.meet? a b = some m := by
  have := (validateSieves_sound S h).2.2.2
  simp only [Poset.hasMeets, List.all_eq_true] at this
  exact Option.isSome_iff_exists.mp (this a ha b hb)

/-- Pulling a sieve back along `v` keeps exactly its members below `v`. -/
theorem mem_pullback (h : validateSieves S = .ok ()) {s : List Nat} (hs : ∀ g ∈ s, g ∈ S.poset.objects)
    {v w : Nat} (hv : v ∈ S.poset.objects) (hw : w ∈ S.poset.down v) :
    mem S.poset (pullback S.poset s v) w = mem S.poset s w := by
  obtain ⟨hwo, hwv⟩ := mem_down.mp hw
  apply Bool.eq_iff_iff.mpr
  simp only [mem, pullback, List.any_eq_true, List.mem_filterMap]
  constructor
  · rintro ⟨m, ⟨g, hg, hm⟩, hle⟩
    exact ⟨g, hg, trans' h hle (meet_spec hm).2.2.1⟩
  · rintro ⟨g, hg, hle⟩
    obtain ⟨m, hm⟩ := has_meet h hv (hs g hg)
    exact ⟨m, ⟨g, hg, hm⟩, (meet_spec hm).2.2.2 w hwo hwv hle⟩

/-! ## Mathlib sieves as generator lists -/

/-- `w` is a member of the Mathlib sieve `R` on `u`. -/
def Member {u : Ob S h} (R : Sieve u) (w : Nat) : Prop :=
  ∃ (hw : w ∈ S.poset.objects) (hle : S.poset.leq w u.val = true),
    R.arrows (homOfLE (show (⟨w, hw⟩ : Ob S h) ≤ u from hle))

open scoped Classical in
/-- The members of `R`, as a generator list. -/
noncomputable def gens {u : Ob S h} (R : Sieve u) : List Nat := (S.poset.down u.val).filter fun w => decide (Member R w)

theorem gens_objects {u : Ob S h} (R : Sieve u) : ∀ g ∈ gens R, g ∈ S.poset.objects := by
  intro g hg
  simp only [gens, List.mem_filter] at hg
  exact (mem_down.mp hg.1).1

theorem member_down {u : Ob S h} (R : Sieve u) {g w : Nat} (hg : Member R g) (hw : w ∈ S.poset.objects)
    (hwg : S.poset.leq w g = true) : Member R w := by
  obtain ⟨hgo, hgu, hR⟩ := hg
  refine ⟨hw, trans' h hwg hgu, ?_⟩
  have := R.downward_closed hR (homOfLE (show (⟨w, hw⟩ : Ob S h) ≤ ⟨g, hgo⟩ from hwg))
  simpa using this

/-- On `↓u`, membership in the generator list of `R` is membership in `R`. -/
theorem mem_gens {u : Ob S h} (R : Sieve u) {w : Nat} (hw : w ∈ S.poset.down u.val) :
    mem S.poset (gens R) w = true ↔ Member R w := by
  obtain ⟨hwo, -⟩ := mem_down.mp hw
  simp only [mem, List.any_eq_true, gens, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨g, ⟨-, hg⟩, hwg⟩
    exact member_down R hg hwo hwg
  · intro hm
    exact ⟨w, ⟨hw, hm⟩, (poset_sound h).1 w hwo⟩

/-- Membership of `w ≤ v ≤ u` in the pullback of `R` along `v ≤ u` is membership in `R`. -/
theorem member_pullback {u v : Ob S h} (R : Sieve u) (f : v ⟶ u) {w : Nat} :
    Member (R.pullback f) w ↔ Member R w ∧ S.poset.leq w v.val = true := by
  constructor
  · rintro ⟨hwo, hwv, hR⟩
    refine ⟨⟨hwo, trans' h hwv (leOfHom f), ?_⟩, hwv⟩
    have : R.arrows (homOfLE (show (⟨w, hwo⟩ : Ob S h) ≤ v from hwv) ≫ f) := hR
    convert this using 1
  · rintro ⟨⟨hwo, _hwu, hR⟩, hwv⟩
    refine ⟨hwo, hwv, ?_⟩
    show R.arrows (_ ≫ f)
    convert hR using 1

/-! ## Covering is invariant under presenting the same sieve -/

theorem sameSieve_iff {P : Poset} {u : Nat} {s t : List Nat} :
    sameSieve P u s t = true ↔ ∀ w ∈ P.down u, mem P s w = mem P t w := by
  simp [sameSieve]

theorem covering_congr {u : Nat} {s t : List Nat} (hst : ∀ w ∈ S.poset.down u, mem S.poset s w = mem S.poset t w) :
    S.isCovering u s = S.isCovering u t := by
  apply Bool.eq_iff_iff.mpr
  simp only [FinSite.isCovering, List.any_eq_true, sameSieve_iff]
  constructor
  · rintro ⟨c, hc, e⟩; exact ⟨c, hc, fun w hw => (hst w hw).symm.trans (e w hw)⟩
  · rintro ⟨c, hc, e⟩; exact ⟨c, hc, fun w hw => (hst w hw).trans (e w hw)⟩

theorem lookup_mem {l : List (Nat × List (List Nat))} {u : Nat} {v : List (List Nat)} (e : l.lookup u = some v) :
    (u, v) ∈ l := by
  induction l with
  | nil => simp at e
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup] at e
    split at e
    · rename_i hab; simp only [beq_iff_eq] at hab; cases e; simp [hab]
    · exact List.mem_cons_of_mem _ (ih e)

theorem covering_objects (h : validateSieves S = .ok ()) {u : Nat} {c : List Nat} (hc : c ∈ S.coverings u) :
    ∀ g ∈ c, g ∈ S.poset.objects := by
  unfold validateSieves at h
  obtain ⟨-, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨ht, -⟩ := need_bind_ok h
  simp only [FinSite.typedGenerators, List.all_eq_true, Bool.and_eq_true] at ht
  unfold FinSite.coverings at hc
  cases e : S.covers.lookup u with
  | none => rw [e] at hc; simp at hc
  | some v =>
    rw [e] at hc
    intro g hg
    simpa using ((ht (u, v) (lookup_mem e)).2 c hc g hg).1

theorem filter_mem_subsets (p : Nat → Bool) : ∀ l : List Nat, l.filter p ∈ subsets l
  | [] => by simp [subsets]
  | a :: l => by
    simp only [List.filter_cons, subsets, List.mem_append, List.mem_map]
    split
    · exact Or.inr ⟨_, filter_mem_subsets p l, rfl⟩
    · exact Or.inl (filter_mem_subsets p l)

/-! ## The topology -/

/-- The covering sieves of an accepted site, as a Mathlib Grothendieck topology on the poset. -/
@[gaimua_req "GM-SIT-004"]
noncomputable def toTopology (h : validateSieves S = .ok ()) : GrothendieckTopology (Ob S h) where
  sieves u := {R | S.isCovering u.val (gens R) = true}
  top_mem' u := by
    show S.isCovering u.val (gens (⊤ : Sieve u)) = true
    refine (covering_congr (s := gens (⊤ : Sieve u)) (t := [u.val]) ?_).trans
      ((validateSieves_sound S h).1 u.val u.mem)
    intro w hw
    obtain ⟨hwo, hwu⟩ := mem_down.mp hw
    apply Bool.eq_iff_iff.mpr
    rw [mem_gens _ hw]
    simp only [mem, List.any_cons, List.any_nil, Bool.or_false]
    exact ⟨fun _ => hwu, fun _ => ⟨hwo, hwu, trivial⟩⟩
  pullback_stable' := by
    intro X Y R f hR
    show S.isCovering Y.val (gens (R.pullback f)) = true
    have hR' : S.isCovering X.val (gens R) = true := hR
    have hYX : S.poset.leq Y.val X.val = true := leOfHom f
    simp only [FinSite.isCovering, List.any_eq_true] at hR'
    obtain ⟨c, hc, e⟩ := hR'
    have e' := sameSieve_iff.mp e
    have hst := (validateSieves_sound S h).2.1 X.val X.mem c hc Y.val (mem_down.mpr ⟨Y.mem, hYX⟩)
    refine (covering_congr (s := gens (R.pullback f)) (t := pullback S.poset c Y.val) ?_).trans hst
    intro w hw
    obtain ⟨hwo, hwY⟩ := mem_down.mp hw
    have hwX : w ∈ S.poset.down X.val := mem_down.mpr ⟨hwo, trans' h hwY hYX⟩
    rw [mem_pullback h (covering_objects h hc) Y.mem hw, ← e' w hwX]
    apply Bool.eq_iff_iff.mpr
    rw [mem_gens _ hw, mem_gens _ hwX, member_pullback]
    exact ⟨fun hm => hm.1, fun hm => ⟨hm, hwY⟩⟩
  transitive' := by
    intro X R hR T hT
    show S.isCovering X.val (gens T) = true
    have hR' : S.isCovering X.val (gens R) = true := hR
    simp only [FinSite.isCovering, List.any_eq_true] at hR'
    obtain ⟨c, hc, e⟩ := hR'
    have e' := sameSieve_iff.mp e
    have hloc := (validateSieves_sound S h).2.2.1 X.val X.mem c hc (gens T)
    apply hloc
    · simp only [allSieves, List.mem_filter, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      refine ⟨filter_mem_subsets _ _, fun w hw x hx => ?_⟩
      by_cases hxw : S.poset.leq x w = true
      · right
        have hw' : Member T w := by
          simp only [gens, List.mem_filter, decide_eq_true_eq] at hw; exact hw.2
        have hxg : x ∈ gens T := by
          simp only [gens, List.mem_filter, decide_eq_true_eq]
          exact ⟨hx, member_down T hw' (mem_down.mp hx).1 hxw⟩
        simpa using hxg
      · left; simpa using hxw
    · intro v hv hcv
      obtain ⟨hvo, hvX⟩ := mem_down.mp hv
      have hm : mem S.poset (gens R) v = true := by rw [e' v hv]; exact hcv
      obtain ⟨_hvo, _hvX, hRv⟩ := (mem_gens _ hv).mp hm
      let f : (⟨v, hvo⟩ : Ob S h) ⟶ X := homOfLE (show (⟨v, hvo⟩ : Ob S h) ≤ X from hvX)
      have hcov : S.isCovering v (gens (T.pullback f)) = true := hT hRv
      refine (covering_congr (s := pullback S.poset (gens T) v) (t := gens (T.pullback f)) ?_).trans hcov
      intro w hw
      obtain ⟨hwo, hwv⟩ := mem_down.mp hw
      have hwX : w ∈ S.poset.down X.val := mem_down.mpr ⟨hwo, trans' h hwv hvX⟩
      rw [mem_pullback h (gens_objects T) hvo hw]
      apply Bool.eq_iff_iff.mpr
      rw [mem_gens _ hwX, mem_gens (u := ⟨v, hvo⟩) _ hw, member_pullback]
      exact ⟨fun hm => ⟨hm, hwv⟩, fun hm => hm.1⟩

/-- **A Mathlib sieve covers exactly when its members present a declared covering sieve.** -/
@[gaimua_req "GM-SIT-004"]
theorem covers_iff (h : validateSieves S = .ok ()) (u : Ob S h) (R : Sieve u) :
    R ∈ (toTopology h) u ↔ ∃ c ∈ S.coverings u.val, ∀ w ∈ S.poset.down u.val, mem S.poset c w ↔ Member R w := by
  show S.isCovering u.val (gens R) = true ↔ _
  simp only [FinSite.isCovering, List.any_eq_true, sameSieve_iff]
  constructor
  · rintro ⟨c, hc, e⟩
    exact ⟨c, hc, fun w hw => by rw [← e w hw]; exact mem_gens R hw⟩
  · rintro ⟨c, hc, e⟩
    refine ⟨c, hc, fun w hw => Bool.eq_iff_iff.mpr ?_⟩
    rw [mem_gens R hw]
    exact (e w hw).symm

end GaiMua.Site.Align
