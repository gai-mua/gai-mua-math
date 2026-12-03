module

public import GaiMua.Core.Math.Finite
public import GaiMua.Core.Artifact.Check

/-!
# Chapter 12 and Chapter 59: finite posets, finite sites, presheaves and the sheaf condition

The executable fragment of [S01, Vol. IV, §19.1, p. 10010]: a finite poset regarded as a thin category, with a meet
for every pair of objects so that the categorical pullback is the meet; sieves stored by generators; the
covering-sieve table closed under maximality, pullback and local character. "No arbitrary category, arbitrary
Grothendieck topology, or arbitrary limit computation is hidden behind this interface."

* `validatePoset` (ALG-018): the relation is reflexive, antisymmetric and transitive on the declared objects
  (`validatePoset_sound`); mutually comparable distinct objects are refused with `F-SCH-POSET-VIOLATED`.
* `validateSieves`, `validatePretopology` (ALG-019, `[GM-SIT-004]`): the two presentations, recorded, and the three
  axioms verified on construction (`validateSieves_sound`); a covering sieve whose pullback is not covering is
  refused with the failing pullback exhibited (`[GM-ALG-040]`). A pretopology generates its topology, whose axioms
  are then verified in turn.
* `validatePresheaf` (ALG-020): identity and composition laws, variance and totality of the restriction tables.
* `sheafVerdict` (ALG-021, `[GM-SIT-005]`): by the equalizer criterion (families on the generators agreeing on the
  pairwise meets) or by the sieve criterion (families on every member of the sieve); the verdict is `Sheaf`,
  `Separated` or `Neither`, with the failing matching family. `sheafVerdict_sound`: a `Sheaf` verdict means every
  matching family, over every covering sieve, has exactly one amalgamation; this covers the empty cover, which
  requires exactly one global section (`[GM-ALG-042]`).
* `plus` and `sheafify` (`[GM-SIT-006]`): on a finite site the sheafification is constructed by the plus
  construction applied twice, each colimit attained at the least covering sieve; outside the finite fragment the
  universal property is returned as an obligation.
* `collapse` (`[GM-SIT-008]`): a truth value is a closed sieve; it is read as a boolean only when maximal or empty
  (`collapse_sound`).
-/

@[expose] public section

namespace GaiMua.Site

open Finite

/-! ## Enumeration -/

/-- Every choice of one element from each list, in order. -/
def choices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | l :: L => l.flatMap fun a => (choices L).map (a :: ·)

/-- `t` picks its `i`-th element from the `i`-th list. -/
def IsChoice {α : Type} : List α → List (List α) → Prop
  | [], [] => True
  | a :: t, l :: L => a ∈ l ∧ IsChoice t L
  | _, _ => False

theorem mem_choices {α : Type} : ∀ (L : List (List α)) (t : List α), IsChoice t L → t ∈ choices L
  | [], [], _ => by simp [choices]
  | l :: L, a :: t, ⟨ha, ht⟩ => by
    simp only [choices, List.mem_flatMap, List.mem_map]
    exact ⟨a, ha, t, mem_choices L t ht, rfl⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- Every sub-list, keeping order. -/
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => subsets l ++ (subsets l).map (a :: ·)

/-! ## Finite posets (ALG-018) -/

structure Poset where
  objects : List Nat
  le : List (Nat × Nat)
  deriving Repr

namespace Poset

def leq (P : Poset) (a b : Nat) : Bool := P.le.contains (a, b)
def down (P : Poset) (u : Nat) : List Nat := P.objects.filter (P.leq · u)
def known (P : Poset) : Bool := P.le.all fun e => P.objects.contains e.1 && P.objects.contains e.2
def reflexive (P : Poset) : Bool := P.objects.all fun x => P.leq x x
def antisymmetric (P : Poset) : Bool := P.le.all fun e => e.1 == e.2 || !P.leq e.2 e.1
def transitive (P : Poset) : Bool := P.le.all fun e => P.le.all fun e' => e.2 != e'.1 || P.leq e.1 e'.2

/-- `m` is the meet of `a` and `b`: a lower bound above every lower bound. -/
def isMeet (P : Poset) (a b m : Nat) : Bool :=
  P.leq m a && P.leq m b && P.objects.all fun w => !(P.leq w a && P.leq w b) || P.leq w m

def meet? (P : Poset) (a b : Nat) : Option Nat := P.objects.find? (P.isMeet a b)
def hasMeets (P : Poset) : Bool := P.objects.all fun a => P.objects.all fun b => (P.meet? a b).isSome

end Poset

theorem leq_iff (P : Poset) (a b : Nat) : P.leq a b = true ↔ (a, b) ∈ P.le := by
  simp [Poset.leq]

/-- ALG-018: a literal finite poset, as a thin category. -/
@[gaimua_req "GM-ALG-038"]
def validatePoset (P : Poset) : R Unit := do
  need (decide P.objects.Nodup) "F-SCH-POSET-VIOLATED" "an object is named twice"
  need P.known "F-SCH-POSET-VIOLATED" "the relation names an unknown object"
  need P.reflexive "F-SCH-POSET-VIOLATED" "the relation is not reflexive"
  need P.antisymmetric "F-SCH-POSET-VIOLATED" "two distinct objects are mutually comparable"
  need P.transitive "F-SCH-POSET-VIOLATED" "the relation is not transitive"

/-- A poset the validator accepts is reflexive, antisymmetric and transitive. -/
@[gaimua_req "GM-ALG-038"]
theorem validatePoset_sound (P : Poset) (h : validatePoset P = .ok ()) :
    (∀ x ∈ P.objects, P.leq x x = true) ∧ (∀ a b, P.leq a b = true → P.leq b a = true → a = b) ∧
      (∀ a b c, P.leq a b = true → P.leq b c = true → P.leq a c = true) := by
  unfold validatePoset at h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨hr, h⟩ := need_bind_ok h
  obtain ⟨ha, h⟩ := need_bind_ok h
  have ht := need_ok h
  simp only [Poset.reflexive, Poset.antisymmetric, Poset.transitive, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', bne_iff_ne, ne_eq] at hr ha ht
  refine ⟨hr, fun a b hab hba => ?_, fun a b c hab hbc => ?_⟩
  · rcases ha (a, b) ((leq_iff P a b).mp hab) with e | e
    · exact e
    · simp_all
  · rcases ht (a, b) ((leq_iff P a b).mp hab) (b, c) ((leq_iff P b c).mp hbc) with e | e
    · exact absurd rfl e
    · exact e

/-! ## Sieves and sites (ALG-019) -/

/-- Membership in the sieve generated by `gens`. -/
def mem (P : Poset) (gens : List Nat) (w : Nat) : Bool := gens.any fun g => P.leq w g

/-- Two generator lists present the same sieve on `u`. -/
def sameSieve (P : Poset) (u : Nat) (s t : List Nat) : Bool := (P.down u).all fun w => mem P s w == mem P t w

/-- The pullback of a sieve along `v ≤ u`: generated by the meets of `v` with the generators. -/
def pullback (P : Poset) (s : List Nat) (v : Nat) : List Nat := s.filterMap (P.meet? v ·)

/-- The down-closed subsets of `↓u`: every sieve on `u`, each given by its elements. -/
def allSieves (P : Poset) (u : Nat) : List (List Nat) :=
  (subsets (P.down u)).filter fun l => l.all fun w => (P.down u).all fun x => !P.leq x w || l.contains x

inductive Presentation where
  | coveringSieves
  | pretopology
  deriving DecidableEq, Repr

def Presentation.name : Presentation → String
  | .coveringSieves => "CoveringSieves"
  | .pretopology => "Pretopology"

structure FinSite where
  poset : Poset
  covers : List (Nat × List (List Nat))
  presentation : Presentation

namespace FinSite

def coverings (S : FinSite) (u : Nat) : List (List Nat) := (S.covers.lookup u).getD []
def isCovering (S : FinSite) (u : Nat) (s : List Nat) : Bool := (S.coverings u).any (sameSieve S.poset u s ·)

def typedGenerators (S : FinSite) : Bool := S.covers.all fun e =>
  S.poset.objects.contains e.1 && e.2.all fun s => s.all fun g => S.poset.objects.contains g && S.poset.leq g e.1

def maximality (S : FinSite) : Bool := S.poset.objects.all fun u => S.isCovering u [u]

def stability (S : FinSite) : Bool := S.poset.objects.all fun u => (S.coverings u).all fun s =>
  (S.poset.down u).all fun v => S.isCovering v (pullback S.poset s v)

def locality (S : FinSite) : Bool := S.poset.objects.all fun u =>
  let rs := allSieves S.poset u
  (S.coverings u).all fun s => rs.all fun r =>
    !((S.poset.down u).all fun v => !mem S.poset s v || S.isCovering v (pullback S.poset r v)) || S.isCovering u r

end FinSite

/-- The first covering sieve whose pullback is not covering: `(u, sieve, v)`, exhibited by the refusal. -/
def failingPullback (S : FinSite) : Option (Nat × List Nat × Nat) :=
  S.poset.objects.findSome? fun u => (S.coverings u).findSome? fun s =>
    ((S.poset.down u).find? fun v => !S.isCovering v (pullback S.poset s v)).map fun v => (u, s, v)

/-- ALG-019 on the covering-sieve presentation: the three axioms, verified on construction (`[GM-SIT-004]`). -/
@[gaimua_req "GM-SIT-004" "GM-ALG-040" "GM-ALG-143"]
def validateSieves (S : FinSite) : R Unit := do
  validatePoset S.poset
  need S.poset.hasMeets "F-SIT-SITE-UNCONSTRUCTED" "a pair of objects has no meet; the pullback is the meet"
  need S.typedGenerators "F-SIT-AXIOM-UNVERIFIED" "a generator is not an object below the object it covers"
  need S.maximality "F-SIT-AXIOM-UNVERIFIED" "maximality: the maximal sieve does not cover"
  need S.stability "F-SIT-AXIOM-UNVERIFIED"
    (match failingPullback S with
     | some (u, s, v) => s!"pullback stability: the covering sieve {s} on {u} pulls back to {pullback S.poset s v} on {v}, which does not cover"
     | none => "pullback stability")
  need S.locality "F-SIT-AXIOM-UNVERIFIED" "local character: a sieve that is locally covering does not cover"

/-- A site the validator accepts satisfies the three axioms on every object. -/
@[gaimua_req "GM-SIT-004" "GM-ALG-040"]
theorem validateSieves_sound (S : FinSite) (h : validateSieves S = .ok ()) :
    (∀ u ∈ S.poset.objects, S.isCovering u [u] = true) ∧
    (∀ u ∈ S.poset.objects, ∀ s ∈ S.coverings u, ∀ v ∈ S.poset.down u, S.isCovering v (pullback S.poset s v) = true) ∧
    (∀ u ∈ S.poset.objects, ∀ s ∈ S.coverings u, ∀ r ∈ allSieves S.poset u,
      (∀ v ∈ S.poset.down u, mem S.poset s v = true → S.isCovering v (pullback S.poset r v) = true) →
        S.isCovering u r = true) ∧
    S.poset.hasMeets = true := by
  unfold validateSieves at h
  obtain ⟨-, -, h⟩ := bind_ok h
  obtain ⟨hm, h⟩ := need_bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨h1, h⟩ := need_bind_ok h
  obtain ⟨h2, h⟩ := need_bind_ok h
  have h3 := need_ok h
  simp only [FinSite.maximality, FinSite.stability, List.all_eq_true] at h1 h2
  refine ⟨h1, h2, fun u hu s hs r hr hloc => ?_, hm⟩
  have hall : ((S.poset.down u).all fun v => !mem S.poset s v || S.isCovering v (pullback S.poset r v)) = true := by
    refine List.all_eq_true.mpr fun v hv => ?_
    cases hs' : mem S.poset s v
    · simp
    · simp [hloc v hv hs']
  simp only [FinSite.locality, List.all_eq_true] at h3
  have := h3 u hu s hs r hr
  rw [hall] at this
  simpa using this

/-- The pretopology presentation: covering families on each object. -/
structure Pretopology where
  poset : Poset
  families : List (Nat × List (List Nat))

namespace Pretopology

def K (T : Pretopology) (u : Nat) : List (List Nat) := (T.families.lookup u).getD []
def sameFamily (a b : List Nat) : Bool := a.all b.contains && b.all a.contains
def isFamily (T : Pretopology) (u : Nat) (f : List Nat) : Bool := (T.K u).any (sameFamily f ·)

def identity (T : Pretopology) : Bool := T.poset.objects.all fun u => T.isFamily u [u]
def stability (T : Pretopology) : Bool := T.poset.objects.all fun u => (T.K u).all fun f =>
  (T.poset.down u).all fun v => T.isFamily v (f.filterMap (T.poset.meet? v ·))
def transitivity (T : Pretopology) : Bool := T.poset.objects.all fun u => (T.K u).all fun f =>
  (choices (f.map T.K)).all fun choice => T.isFamily u choice.flatten

/-- The topology a pretopology generates: a sieve covers when it contains a covering family. -/
def generated (T : Pretopology) : FinSite :=
  ⟨T.poset, T.poset.objects.map (fun u => (u, (allSieves T.poset u).filter fun r =>
    (T.K u).any fun f => f.all (mem T.poset r))), .pretopology⟩

end Pretopology

/-- ALG-019 on the pretopology presentation: the pretopology axioms, then the axioms of the topology it generates. -/
@[gaimua_req "GM-SIT-004" "GM-ALG-040"]
def validatePretopology (T : Pretopology) : R FinSite := do
  validatePoset T.poset
  need T.poset.hasMeets "F-SIT-SITE-UNCONSTRUCTED" "a pair of objects has no meet; the pullback is the meet"
  need (T.families.all fun e => T.poset.objects.contains e.1 && e.2.all fun f => f.all (T.poset.leq · e.1))
    "F-SIT-AXIOM-UNVERIFIED" "a covering family has a member that is not below the object it covers"
  need T.identity "F-SIT-AXIOM-UNVERIFIED" "identity: the identity family does not cover"
  need T.stability "F-SIT-AXIOM-UNVERIFIED" "stability: a covering family does not pull back to a covering family"
  need T.transitivity "F-SIT-AXIOM-UNVERIFIED" "transitivity: a composite of covering families does not cover"
  let S := T.generated
  validateSieves S
  pure S

/-! ## Presheaves of finite sets (ALG-020) -/

structure Presheaf where
  sections : List (Nat × List Nat)
  res : List ((Nat × Nat) × List (Nat × Nat))

namespace Presheaf

def F (X : Presheaf) (u : Nat) : List Nat := (X.sections.lookup u).getD []
def map? (X : Presheaf) (u v x : Nat) : Option Nat := (X.res.lookup (u, v)).bind (·.lookup x)

end Presheaf

/-- ALG-020: the restriction tables are typed, contravariant, total, unital and compose. -/
@[gaimua_req "GM-ALG-041"]
def validatePresheaf (P : Poset) (X : Presheaf) : R Unit := do
  need (P.objects.all fun u => (X.sections.lookup u).isSome) "F-SIT-PRESHEAF-NOT-FUNCTORIAL"
    "an object has no set of sections"
  need (X.res.all fun e => P.leq e.1.2 e.1.1) "F-SIT-PRESHEAF-NOT-FUNCTORIAL"
    "wrong variance: a restriction runs from an object to one that is not below it"
  need (P.objects.all fun u => (P.down u).all fun v => (X.F u).all fun x =>
      (X.map? u v x).any (X.F v).contains) "F-SIT-PRESHEAF-NOT-FUNCTORIAL"
    "a restriction map is missing, not total, or leaves the sections of its codomain"
  need (P.objects.all fun u => (X.F u).all fun x => X.map? u u x == some x) "F-SIT-PRESHEAF-NOT-FUNCTORIAL"
    "identity counterexample: the restriction along an identity moves a section"
  need (P.objects.all fun u => (P.down u).all fun v => (P.down v).all fun w => (X.F u).all fun x =>
      (X.map? u v x).bind (X.map? v w ·) == X.map? u w x) "F-SIT-PRESHEAF-NOT-FUNCTORIAL"
    "composition counterexample: restricting in two steps differs from restricting at once"

/-- A presheaf the checker accepts has unital and composing restrictions on its sections. -/
@[gaimua_req "GM-ALG-041"]
theorem validatePresheaf_sound (P : Poset) (X : Presheaf) (h : validatePresheaf P X = .ok ()) :
    (∀ u ∈ P.objects, ∀ x ∈ X.F u, X.map? u u x = some x) ∧
    (∀ u ∈ P.objects, ∀ v ∈ P.down u, ∀ w ∈ P.down v, ∀ x ∈ X.F u,
      (X.map? u v x).bind (X.map? v w ·) = X.map? u w x) := by
  unfold validatePresheaf at h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨hi, h⟩ := need_bind_ok h
  have hc := need_ok h
  simp only [List.all_eq_true, beq_iff_eq] at hi hc
  exact ⟨hi, hc⟩

/-- ALG-020's prohibited conclusion: the sections of a presheaf table are opaque atoms, read as a table. -/
@[gaimua_req "GM-ALG-041"]
def readAtoms (reading : String) : R Unit :=
  need (reading == "table") "F-SIT-ATOMS-AS-OBJECTS"
    s!"the sections are opaque atoms of a table; they are not read as {reading}"

/-! ## The sheaf condition (ALG-021) -/

inductive Criterion where
  | equalizer
  | sieve
  deriving DecidableEq, Repr

inductive Verdict where
  | sheaf
  | separated
  | neither
  deriving DecidableEq, Repr

def Verdict.name : Verdict → String
  | .sheaf => "Sheaf"
  | .separated => "Separated"
  | .neither => "Neither"

/-- The members on which a family is given: the generators (equalizer) or every member of the sieve (sieve). -/
def members (P : Poset) (c : Criterion) (u : Nat) (gens : List Nat) : List Nat :=
  match c with
  | .equalizer => gens
  | .sieve => (P.down u).filter (mem P gens)

/-- A family `t` on the members is matching: for the equalizer, the restrictions to each pairwise meet agree; for
the sieve, each value restricts to the value at every member below it. -/
def matching (P : Poset) (X : Presheaf) (c : Criterion) (ms t : List Nat) : Bool :=
  let pairs := ms.zip t
  match c with
  | .equalizer => pairs.all fun a => pairs.all fun b =>
      match P.meet? a.1 b.1 with
      | some m => X.map? a.1 m a.2 == X.map? b.1 m b.2
      | none => false
  | .sieve => pairs.all fun a => pairs.all fun b => !P.leq b.1 a.1 || X.map? a.1 b.1 a.2 == some b.2

/-- The amalgamations of a family: the global sections restricting to it. -/
def amalgamations (X : Presheaf) (u : Nat) (ms t : List Nat) : List Nat :=
  (X.F u).filter fun s => (ms.zip t).all fun a => X.map? u a.1 s == some a.2

/-- Every matching family over every covering sieve, with its number of amalgamations. -/
def census (S : FinSite) (X : Presheaf) (c : Criterion) : List (Nat × List Nat × List Nat × Nat) :=
  S.poset.objects.flatMap fun u => (S.coverings u).flatMap fun gens =>
    let ms := members S.poset c u gens
    ((choices (ms.map X.F)).filter (matching S.poset X c ms)).map fun t =>
      (u, gens, t, (amalgamations X u ms t).length)

/-- The verdict, with the first matching family that does not glue uniquely: `(object, sieve, family, count)`. -/
def sheafVerdict (S : FinSite) (X : Presheaf) (c : Criterion) : Verdict × Option (Nat × List Nat × List Nat × Nat) :=
  let cs := census S X c
  let v := if cs.all (·.2.2.2 == 1) then Verdict.sheaf else if cs.all (·.2.2.2 ≤ 1) then .separated else .neither
  (v, cs.find? (·.2.2.2 != 1))

/-- ALG-021 on a validated site and a validated presheaf (`[GM-ALG-039]`). -/
@[gaimua_req "GM-SIT-005" "GM-ALG-039" "GM-ALG-042"]
def checkSheaf (S : FinSite) (X : Presheaf) (c : Criterion) :
    R (Verdict × Option (Nat × List Nat × List Nat × Nat)) := do
  match validateSieves S with
  | .error (_, d) => throw ("F-SIT-UNVALIDATED-SITE", s!"unsupported: the site is not validated ({d})")
  | .ok () => pure ()
  validatePresheaf S.poset X
  pure (sheafVerdict S X c)

/-- A `Sheaf` verdict: every family of sections on the members of a covering sieve that is matching has exactly
one amalgamation. For the empty sieve the only family is the empty one, so there is exactly one global section. -/
@[gaimua_req "GM-SIT-005" "GM-ALG-042"]
theorem sheafVerdict_sound (S : FinSite) (X : Presheaf) (c : Criterion) (hv : (sheafVerdict S X c).1 = .sheaf) :
    ∀ u ∈ S.poset.objects, ∀ gens ∈ S.coverings u, ∀ t : List Nat,
      IsChoice t ((members S.poset c u gens).map X.F) →
      matching S.poset X c (members S.poset c u gens) t = true →
      (amalgamations X u (members S.poset c u gens) t).length = 1 := by
  intro u hu gens hg t ht hm
  simp only [sheafVerdict] at hv
  split at hv
  · rename_i hall
    have hmem : (u, gens, t, (amalgamations X u (members S.poset c u gens) t).length) ∈ census S X c := by
      simp only [census, List.mem_flatMap, List.mem_map, List.mem_filter]
      refine ⟨u, hu, gens, hg, t, ⟨?_, hm⟩, rfl⟩
      exact mem_choices _ t ht
    have := List.all_eq_true.mp hall _ hmem
    simpa using this
  · split at hv <;> cases hv

/-- A `Separated` or `Sheaf` verdict: no matching family has two amalgamations. -/
@[gaimua_req "GM-SIT-005"]
theorem separated_sound (S : FinSite) (X : Presheaf) (c : Criterion) (hv : (sheafVerdict S X c).1 ≠ .neither) :
    ∀ u ∈ S.poset.objects, ∀ gens ∈ S.coverings u, ∀ t : List Nat,
      IsChoice t ((members S.poset c u gens).map X.F) →
      matching S.poset X c (members S.poset c u gens) t = true →
      (amalgamations X u (members S.poset c u gens) t).length ≤ 1 := by
  intro u hu gens hg t ht hm
  have hmem : (u, gens, t, (amalgamations X u (members S.poset c u gens) t).length) ∈ census S X c := by
    simp only [census, List.mem_flatMap, List.mem_map, List.mem_filter]
    refine ⟨u, hu, gens, hg, t, ⟨?_, hm⟩, rfl⟩
    exact mem_choices _ t ht
  simp only [sheafVerdict] at hv
  split at hv
  · rename_i hall
    have := List.all_eq_true.mp hall _ hmem
    simp at this
    omega
  · split at hv
    · rename_i hall
      have := List.all_eq_true.mp hall _ hmem
      simpa using this
    · exact absurd rfl hv

/-! ## Sheafification (`[GM-SIT-006]`) -/

/-- The least covering sieve of `u`, by its elements: the intersection of the covering sieves. On a validated
site finite intersections of covering sieves cover, so the colimit of the plus construction is attained here. -/
def leastCover (S : FinSite) (u : Nat) : List Nat :=
  (S.poset.down u).filter fun w => (S.coverings u).all fun s => mem S.poset s w

/-- One plus construction: `X⁺(u)` is the set of matching families on the least covering sieve of `u`, numbered in
the order of enumeration; restriction to `v ≤ u` keeps the values on the least covering sieve of `v`. -/
def plus (S : FinSite) (X : Presheaf) : Presheaf :=
  let fam (u : Nat) : List (List Nat) :=
    let ms := leastCover S u
    (choices (ms.map X.F)).filter (matching S.poset X .sieve ms)
  let restrict (u v : Nat) (t : List Nat) : List Nat :=
    (leastCover S v).map fun w => (((leastCover S u).zip t).lookup w).getD 0
  ⟨S.poset.objects.map (fun u => (u, List.range (fam u).length)),
   S.poset.objects.flatMap fun u => (S.poset.down u).map fun v =>
     ((u, v), ((fam u).zipIdx.map fun (t, i) => (i, ((fam v).idxOf (restrict u v t))))) ⟩

/-- The sheafification on a finite validated site, `X⁺⁺`; outside the finite fragment, the obligation. -/
inductive Sheafification where
  | constructed (sheaf : Presheaf)
  | obligation (construction : String) (existence uniqueness : String)

@[gaimua_req "GM-SIT-006"]
def sheafify (S : FinSite) (X : Presheaf) (finite : Bool) : R Sheafification :=
  if !finite then .ok (.obligation "Sheafification" "a sheaf with a map from the presheaf exists"
    "every map from the presheaf to a sheaf factors uniquely through it")
  else match validateSieves S with
    | .error (_, d) => .error ("F-SIT-UNVALIDATED-SITE", s!"unsupported: the site is not validated ({d})")
    | .ok () => .ok (.constructed (plus S (plus S X)))

/-- Outside the finite fragment no sheafification is constructed. -/
@[gaimua_req "GM-SIT-006"]
theorem sheafify_infinite (S : FinSite) (X : Presheaf) :
    ∃ c e u, sheafify S X false = .ok (.obligation c e u) := ⟨_, _, _, rfl⟩

/-! ## Truth values as closed sieves (`[GM-SIT-008]`) -/

/-- The closure of a sieve on `u`: the stages at which it is covering. -/
def closure (S : FinSite) (u : Nat) (s : List Nat) : List Nat :=
  (S.poset.down u).filter fun v => S.isCovering v (pullback S.poset s v)

def isClosed (S : FinSite) (u : Nat) (s : List Nat) : Bool :=
  (S.poset.down u).all fun v => !S.isCovering v (pullback S.poset s v) || mem S.poset s v

/-- A truth value is collapsed to a boolean only when its sieve is the maximal or the empty one. -/
@[gaimua_req "GM-SIT-008"]
def collapse (S : FinSite) (u : Nat) (s : List Nat) : R Bool :=
  if sameSieve S.poset u s [u] then .ok true
  else if sameSieve S.poset u s [] then .ok false
  else .error ("F-SIT-TRUTH-COLLAPSED", s!"the truth value at {u} is the sieve generated by {s}; it is neither maximal nor empty")

@[gaimua_req "GM-SIT-008"]
theorem collapse_sound (S : FinSite) (u : Nat) (s : List Nat) (b : Bool) (h : collapse S u s = .ok b) :
    (b = true ∧ sameSieve S.poset u s [u] = true) ∨ (b = false ∧ sameSieve S.poset u s [] = true) := by
  unfold collapse at h
  split at h
  · cases h; exact .inl ⟨rfl, by assumption⟩
  · split at h
    · cases h; exact .inr ⟨rfl, by assumption⟩
    · cases h

/-! ## JSON -/

def natOf (j : Json) : Option Nat :=
  match j with
  | .int i => if 0 ≤ i then some i.toNat else none
  | _ => none

def arrOf (j : Json) : List Json := match j with | .arr xs => xs | _ => []
def natList (j : Json) : List Nat := (arrOf j).filterMap natOf
def pairOf (j : Json) : Option (Nat × Nat) :=
  match j with
  | .arr [a, b] => do pure ((← natOf a), (← natOf b))
  | _ => none

def posetOf (j : Json) : Poset :=
  ⟨natList ((j.get? "objects").getD .null), (arrOf ((j.get? "le").getD .null)).filterMap pairOf⟩

def tableOf (j : Json) (k inner : String) : List (Nat × List (List Nat)) :=
  (arrOf ((j.get? k).getD .null)).filterMap fun e => do
    let u ← (e.get? "object").bind natOf
    pure (u, (arrOf ((e.get? inner).getD .null)).map natList)

def siteShape : Check.Shape := ⟨"Site", [("objects", .nonemptyArr), ("le", .arr),
  ("presentation", .oneOf ["Pretopology", "CoveringSieves"])],
  "F-SIT-PRESENTATION-UNRECORDED", "F-SIT-PRESENTATION-UNRECORDED"⟩

/-- Read and validate a site in either presentation; the presentation is recorded in the result. -/
def siteOfJson (j : Json) : R FinSite := do
  match Check.check siteShape j with
  | .error e => throw (e.code, e.detail)
  | .ok () => pure ()
  let P := posetOf j
  if j.getStr? "presentation" == some "Pretopology" then
    validatePretopology ⟨P, tableOf j "covering_families" "families"⟩
  else
    let S : FinSite := ⟨P, tableOf j "covering_sieves" "sieves", .coveringSieves⟩
    validateSieves S
    pure S

def presheafOf (j : Json) : Presheaf :=
  ⟨(arrOf ((j.get? "sections").getD .null)).filterMap (fun e => do
      pure ((← (e.get? "object").bind natOf), natList ((e.get? "elements").getD .null))),
   (arrOf ((j.get? "restrictions").getD .null)).filterMap (fun e => do
      pure (((← (e.get? "from").bind natOf), (← (e.get? "to").bind natOf)),
        (arrOf ((e.get? "map").getD .null)).filterMap pairOf))⟩

end GaiMua.Site
