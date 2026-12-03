module

public import GaiMua.Core.Math.Site

/-!
# Chapter 13 and Chapter 59: descent — formation, coherence and effectivity kept apart

**The finite descent datum (§13.3, §13.16).** Charts, the overlaps and triple overlaps of the cover's nerve to
degree two, a one-dimensional Rat-vector space on each chart, and on each overlap a comparison
`φᵢⱼ : p₀*xᵢ → p₁*xⱼ`, multiplication by a non-zero rational (orientation fixed once, `CANON-013`). `judge`
returns three separate results (`[GM-SIT-011]`):

* *formation*: the datum is well typed — every overlap has a non-zero comparison, the orientation and the choice
  level of the pullback compositors are recorded (`[GM-SIT-013]`), every triple overlap has its three overlaps;
* *coherence*: on every triple overlap the defect `φᵢₖ⁻¹ ∘ φⱼₖ ∘ φᵢⱼ`, an automorphism of the local object, is the
  identity (`[GM-SIT-038]`); the check is reported as made through dimension two with dimension three open
  (`[GM-SIT-017]`);
* *effectivity*: decided, never derived from coherence. A global object is a non-zero `μ` on the charts with
  `φᵢⱼ μᵢ = μⱼ` on every overlap; it is returned with this certificate, checked (`effective_sound`). Otherwise the
  obstruction is a closed walk in the nerve whose holonomy is not `1`: a degree-one class in `H¹` of the nerve with
  coefficients in `GL₁(Rat)`, supported on the overlaps of the walk, with the comparisons as its representative
  (`[GM-SIT-014]`, `[GM-SIT-019]`). `holonomy_obstructs` is the theorem that makes the obstruction a proof: along any
  closed walk the holonomy of a datum that has a global object is `1`, so a holonomy other than `1` excludes every
  global object.

**Sections on one covering sieve (ALG-024, `[GM-ALG-045]`).** A family of sections glues uniquely, or the
obstruction is returned; a section-level receipt is never converted into an object-level descent certificate.
-/

@[expose] public section

namespace GaiMua.Descent

open Finite

/-! ## The finite descent datum -/

structure Comparison where
  i : Nat
  j : Nat
  value : Rat
  deriving DecidableEq

structure Datum where
  charts : List Nat
  comparisons : List Comparison
  triples : List (Nat × Nat × Nat)
  orientation : Option String
  choiceLevel : Option String

namespace Datum

/-- The comparison along an ordered pair, in either orientation of the overlap. -/
def lam (D : Datum) (a b : Nat) : Option Rat :=
  match D.comparisons.find? (fun c => c.i == a && c.j == b) with
  | some c => some c.value
  | none => (D.comparisons.find? (fun c => c.i == b && c.j == a)).map (fun c => c.value⁻¹)

def isOverlap (D : Datum) (a b : Nat) : Bool := (D.lam a b).isSome

end Datum

/-- The holonomy of a walk `v₀ v₁ … vₖ`: the product of the comparisons along its steps. -/
def holonomy (D : Datum) : List Nat → Option Rat
  | a :: b :: rest => do
    let x ← D.lam a b
    let y ← holonomy D (b :: rest)
    pure (y * x)
  | _ => some 1

/-- A global object: non-zero on every chart and carried to itself by every comparison. -/
def IsGlobal (D : Datum) (μ : Nat → Rat) : Prop :=
  (∀ i ∈ D.charts, μ i ≠ 0) ∧ ∀ c ∈ D.comparisons, c.value * μ c.i = μ c.j

theorem lam_transport (D : Datum) (μ : Nat → Rat) (hg : IsGlobal D μ)
    (hnz : ∀ c ∈ D.comparisons, c.value ≠ 0) (a b : Nat) (x : Rat) (h : D.lam a b = some x) : x * μ a = μ b := by
  unfold Datum.lam at h
  split at h
  · rename_i c hc
    cases h
    have hm := List.mem_of_find?_eq_some hc
    have he := List.find?_some hc
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact hg.2 c hm
  · cases hf : D.comparisons.find? (fun c => c.i == b && c.j == a) with
    | none => simp [hf] at h
    | some c =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have hm := List.mem_of_find?_eq_some hf
      have he := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨rfl, rfl⟩ := he
      have h1 := hg.2 c hm
      have h0 := hnz c hm
      rw [← h1, ← Rat.mul_assoc, Rat.inv_mul_cancel _ h0]
      exact Rat.one_mul _

/-- Along a walk, a global object is carried from the first vertex to the last by the holonomy. -/
theorem holonomy_transport (D : Datum) (μ : Nat → Rat) (hg : IsGlobal D μ)
    (hnz : ∀ c ∈ D.comparisons, c.value ≠ 0) :
    ∀ (w : List Nat) (v : Nat) (h : Rat), holonomy D (v :: w) = some h → h * μ v = μ ((v :: w).getLast (by simp)) := by
  intro w
  induction w with
  | nil => intro v h hh; simp [holonomy] at hh; subst hh; simp
  | cons b rest ih =>
    intro v h hh
    simp only [holonomy, Option.bind_eq_bind] at hh
    cases hx : D.lam v b with
    | none => simp [hx] at hh
    | some x =>
      cases hy : holonomy D (b :: rest) with
      | none => simp [hx, hy] at hh
      | some y =>
        simp [hx, hy] at hh
        subst hh
        have h1 := lam_transport D μ hg hnz v b x hx
        have h2 := ih b y hy
        rw [List.getLast_cons (by simp), Rat.mul_assoc, h1, h2]

/-- **The obstruction is a proof.** If a closed walk in the nerve has holonomy other than `1`, the datum has no
global object. -/
@[gaimua_req "GM-SIT-014" "GM-SIT-011"]
theorem holonomy_obstructs (D : Datum) (hnz : ∀ c ∈ D.comparisons, c.value ≠ 0) (v : Nat) (w : List Nat)
    (hv : v ∈ D.charts) (hclosed : (v :: w).getLast (by simp) = v) (h : Rat) (hh : holonomy D (v :: w) = some h)
    (hne : h ≠ 1) : ¬ ∃ μ, IsGlobal D μ := by
  rintro ⟨μ, hg⟩
  have ht := holonomy_transport D μ hg hnz w v h hh
  rw [hclosed] at ht
  have h0 := hg.1 v hv
  apply hne
  have : (h - 1) * μ v = 0 := by grind
  rcases Rat.mul_eq_zero.mp this with e | e
  · grind
  · exact absurd e h0

/-! ### The three results -/

/-- Formation (`[GM-SIT-013]`): the datum is well typed and records its orientation and choice level. -/
@[gaimua_req "GM-SIT-013" "GM-SIT-011"]
def formation (D : Datum) : R Unit := do
  need (D.orientation == some "i-to-j") "F-DSC-ORIENTATION-UNRECORDED"
    "the orientation of the comparisons is recorded as i-to-j, φij : p0*x_i → p1*x_j (CANON-013)"
  need (D.choiceLevel.any (["Property", "Chosen", "Split"].contains ·)) "F-DSC-COMPOSITOR-OMITTED"
    "the choice level at which the pullback functors are composed is recorded"
  need (decide D.charts.Nodup && D.comparisons.all fun c => D.charts.contains c.i && D.charts.contains c.j && c.i != c.j)
    "F-DSC-FORMATION-FAILED" "a comparison names a chart that is not in the cover, or a chart with itself"
  need (D.comparisons.all fun c => c.value != 0) "F-DSC-FORMATION-FAILED" "a comparison is not an isomorphism"
  need (D.triples.all fun t => D.isOverlap t.1 t.2.1 && D.isOverlap t.2.1 t.2.2 && D.isOverlap t.1 t.2.2)
    "F-DSC-FORMATION-FAILED" "a triple overlap lacks one of its three overlaps"

theorem formation_nonzero (D : Datum) (h : formation D = .ok ()) : ∀ c ∈ D.comparisons, c.value ≠ 0 := by
  unfold formation at h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨h4, -⟩ := need_bind_ok h
  simp only [List.all_eq_true, bne_iff_ne, ne_eq] at h4
  exact h4

/-- The defect on a triple overlap `(i, j, k)`: `φᵢₖ⁻¹ φⱼₖ φᵢⱼ`, an automorphism of `xᵢ`. -/
def defect (D : Datum) (t : Nat × Nat × Nat) : Option Rat := do
  let a ← D.lam t.1 t.2.1
  let b ← D.lam t.2.1 t.2.2
  let c ← D.lam t.1 t.2.2
  pure (c⁻¹ * b * a)

/-- Coherence (`[GM-SIT-038]`): the defect is the identity on every triple overlap. -/
@[gaimua_req "GM-SIT-038" "GM-SIT-011"]
def coherence (D : Datum) : Option (Nat × Nat × Nat × Rat) :=
  D.triples.findSome? fun t =>
    match defect D t with
    | some d => if d == 1 then none else some (t.1, t.2.1, t.2.2, d)
    | none => some (t.1, t.2.1, t.2.2, 0)

/-- A coherent datum has the identity as its defect on every triple overlap. -/
@[gaimua_req "GM-SIT-038"]
theorem coherence_sound (D : Datum) (h : coherence D = none) : ∀ t ∈ D.triples, defect D t = some 1 := by
  intro t ht
  unfold coherence at h
  have := List.findSome?_eq_none_iff.mp h t ht
  revert this
  cases defect D t with
  | none => simp
  | some d => simp only; split <;> simp_all

/-- The search for a global object: propagate along the overlaps, one component at a time (`n` passes). -/
def propagate (D : Datum) : Nat → List (Nat × Rat × Option Nat) → List (Nat × Rat × Option Nat)
  | 0, μ => μ
  | fuel + 1, μ =>
    let known (i : Nat) := (μ.lookup i).isSome
    let step := D.comparisons.foldl (fun acc c =>
      match acc.lookup c.i, acc.lookup c.j with
      | some (m, _), none => acc ++ [(c.j, c.value * m, some c.i)]
      | none, some (m, _) => acc ++ [(c.i, m / c.value, some c.j)]
      | _, _ => acc) μ
    let next := if step.length == μ.length then
        match D.charts.find? (fun i => !known i) with
        | some i => step ++ [(i, 1, none)]
        | none => step
      else step
    propagate D fuel next

/-- The path from a chart up to the root of its component, by the recorded parents. -/
def upPath (μ : List (Nat × Rat × Option Nat)) : Nat → Nat → List Nat
  | 0, v => [v]
  | fuel + 1, v =>
    match μ.lookup v with
    | some (_, some p) => v :: upPath μ fuel p
    | _ => [v]

inductive Effectivity where
  | effective (μ : List (Nat × Rat))
  | notEffective (walk : List Nat) (holonomy : Rat)
  | undetermined (reason : String)

/-- The certificate check for a global object. -/
def checkGlobal (D : Datum) (μ : List (Nat × Rat)) : Bool :=
  D.charts.all (fun i => (μ.lookup i).any (· != 0)) &&
    D.comparisons.all fun c => (c.value * (μ.lookup c.i).getD 0) == (μ.lookup c.j).getD 0

/-- The certificate check for an obstruction: a closed walk from a chart, along overlaps, with holonomy `≠ 1`. -/
def checkObstruction (D : Datum) (w : List Nat) (h : Rat) : Bool :=
  match w with
  | v :: rest => D.charts.contains v && (w.getLast? == some v) && holonomy D (v :: rest) == some h && h != 1
  | [] => false

/-- Effectivity, decided by the certificate search and accepted only through one of the two checks. -/
@[gaimua_req "GM-SIT-011" "GM-SIT-012" "GM-SIT-014"]
def effectivity (D : Datum) : Effectivity :=
  let μ := propagate D (D.charts.length + D.comparisons.length + 1) []
  let flat := μ.map fun (i, m, _) => (i, m)
  if checkGlobal D flat then .effective flat
  else
    match D.comparisons.find? (fun c => c.value * (flat.lookup c.i).getD 0 != (flat.lookup c.j).getD 0) with
    | some c =>
      let n := D.charts.length + 1
      let w := [c.i] ++ upPath μ n c.j ++ ((upPath μ n c.i).reverse.drop 1)
      match holonomy D w with
      | some h => if checkObstruction D w h then .notEffective w h else .undetermined "no certified obstruction"
      | none => .undetermined "no certified obstruction"
    | none => .undetermined "no certified global object"

/-- A returned global object is one: non-zero on every chart and carried by every comparison. -/
@[gaimua_req "GM-SIT-011" "GM-SIT-012"]
theorem effective_sound (D : Datum) (μ : List (Nat × Rat)) (h : effectivity D = .effective μ) :
    checkGlobal D μ = true := by
  unfold effectivity at h
  simp only at h
  split at h
  · cases h; assumption
  · split at h
    · split at h
      · split at h
        · cases h
        · cases h
      · cases h
    · cases h

/-- A returned obstruction is a closed walk whose holonomy is not `1`, from a chart of the cover. -/
@[gaimua_req "GM-SIT-014" "GM-SIT-019"]
theorem notEffective_sound (D : Datum) (w : List Nat) (hv : Rat) (h : effectivity D = .notEffective w hv) :
    checkObstruction D w hv = true := by
  unfold effectivity at h
  simp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · cases h; assumption
        · cases h
      · cases h
    · cases h

/-- **No global object is manufactured.** A certified obstruction from a well-formed datum excludes every global
object, whatever coherence says (`[GM-SIT-011]`: coherence does not imply effectivity). -/
@[gaimua_req "GM-SIT-011" "GM-SIT-014"]
theorem notEffective_no_global (D : Datum) (hf : formation D = .ok ()) (w : List Nat) (hv : Rat)
    (h : effectivity D = .notEffective w hv) : ¬ ∃ μ, IsGlobal D μ := by
  have hc := notEffective_sound D w hv h
  match w, hc with
  | v :: rest, hc =>
    simp only [checkObstruction, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.contains_iff_mem] at hc
    obtain ⟨⟨⟨hmem, hlast⟩, hhol⟩, hne⟩ := hc
    refine holonomy_obstructs D (formation_nonzero D hf) v rest hmem ?_ hv hhol hne
    rw [List.getLast?_eq_some_getLast (by simp)] at hlast
    exact Option.some.inj hlast

/-! ## Sections on one covering sieve (ALG-024) -/

inductive SectionDescent where
  | receipt (global : Nat)
  | noAmalgamation
  | nonUnique (amalgamations : List Nat)
  deriving DecidableEq, Repr

/-- ALG-024: the family `t` on the generators `gens` of a covering sieve of `u`, checked as matching, then glued. -/
@[gaimua_req "GM-ALG-045"]
def certifySections (S : Site.FinSite) (X : Site.Presheaf) (u : Nat) (gens t : List Nat) : R SectionDescent := do
  need (S.isCovering u gens) "F-SIT-UNVALIDATED-SITE" "the family is not on a declared covering sieve"
  need (t.length == gens.length && (gens.zip t).all fun (g, s) => (X.F g).contains s) "F-DSC-FORMATION-FAILED"
    "local typing: a section is not a section over its member"
  need (Site.matching S.poset X .equalizer gens t) "F-DSC-FORMATION-FAILED"
    "overlap mismatch: two members disagree on their meet"
  match Site.amalgamations X u gens t with
  | [s] => pure (.receipt s)
  | [] => pure .noAmalgamation
  | ss => pure (.nonUnique ss)

/-- A section-level receipt is the unique amalgamation of a matching family. -/
@[gaimua_req "GM-ALG-045"]
theorem certifySections_sound (S : Site.FinSite) (X : Site.Presheaf) (u : Nat) (gens t : List Nat) (s : Nat)
    (h : certifySections S X u gens t = .ok (.receipt s)) :
    Site.matching S.poset X .equalizer gens t = true ∧ Site.amalgamations X u gens t = [s] := by
  unfold certifySections at h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨hm, h⟩ := need_bind_ok h
  refine ⟨hm, ?_⟩
  revert h
  cases ha : Site.amalgamations X u gens t with
  | nil => simp [pure, Except.pure]
  | cons a rest =>
    cases rest with
    | nil => simp [pure, Except.pure]
    | cons b rest' => simp [pure, Except.pure]

/-! ## The Čech nerve (ALG-022, `[GM-ALG-043]`) -/

/-- The ordered `(k+1)`-tuples of cover positions, with repetition: the components of degree `k` in `Fam_f(C)`. -/
def tuples (m : Nat) : Nat → List (List Nat)
  | 0 => (List.range m).map ([·])
  | k + 1 => (tuples m k).flatMap fun t => (List.range m).map (t ++ [·])

/-- Degree zero has one component per member of the cover: index duplicates are retained. -/
@[gaimua_req "GM-ALG-043"]
theorem nerve_degree0_retains (m : Nat) : (tuples m 0).length = m := by simp [tuples]

/-- The object of a component: the iterated meet of its members. -/
def componentObject (P : Site.Poset) (objs : List Nat) (t : List Nat) : Option Nat :=
  match t.map (fun i => objs.getD i 0) with
  | [] => none
  | a :: rest => rest.foldl (fun acc b => acc.bind (P.meet? · b)) (some a)

/-- The simplicial identities `dᵢ dⱼ = dⱼ₋₁ dᵢ` (`i < j`) on the components through degree `n`, and each face
lying above its component. -/
def simplicialOk (P : Site.Poset) (objs : List Nat) (m n : Nat) : Bool :=
  (List.range (n + 1)).all fun k => (tuples m k).all fun t =>
    ((List.range t.length).all fun j => (List.range j).all fun i =>
      (t.eraseIdx j).eraseIdx i == (t.eraseIdx i).eraseIdx (j - 1))
    && (k == 0 || (List.range t.length).all fun j =>
      match componentObject P objs t, componentObject P objs (t.eraseIdx j) with
      | some o, some f => P.leq o f
      | _, _ => false)

structure Nerve where
  degrees : List (Nat × List (List Nat × Nat))
  augmentation : Nat
  duplicates : List (Nat × Nat)

/-- ALG-022: the truncated indexed Čech nerve of a cover on a declared covering sieve. -/
@[gaimua_req "GM-ALG-043"]
def nerve (S : Site.FinSite) (u : Nat) (cover : List (Nat × Nat)) (n : Nat) (dedupe : Bool) : R Nerve := do
  need (!dedupe) "F-SIT-DUPLICATE-ERASED" "the nerve retains its index duplicates and its augmentation"
  let objs := cover.map (·.2)
  need (S.isCovering u objs) "F-SIT-UNVALIDATED-SITE" "the cover does not generate a declared covering sieve"
  need (n ≤ 3 && cover.length ^ (n + 1) ≤ 4096) "F-DSC-TRUNCATION-UNRECORDED"
    "invalid truncation: the degree bound exceeds the resource bound of the fragment"
  need S.poset.hasMeets "F-SIT-SITE-UNCONSTRUCTED" "a pair of objects has no meet"
  need (simplicialOk S.poset objs cover.length n) "F-SIT-SITE-UNCONSTRUCTED" "internal identity failure"
  let comps (k : Nat) := (tuples cover.length k).filterMap fun t =>
    (componentObject S.poset objs t).map fun o => (t.map fun i => (cover.getD i (0, 0)).1, o)
  let dup := (List.range cover.length).flatMap fun a => (List.range cover.length).filterMap fun b =>
    if a < b && objs.getD a 0 == objs.getD b 0 then some ((cover.getD a (0, 0)).1, (cover.getD b (0, 0)).1) else none
  pure ⟨(List.range (n + 1)).map (fun k => (k, comps k)), u, dup⟩

/-! ## The cocycle checker (ALG-023, `[GM-ALG-044]`) -/

/-- A presheaf of cyclic groups on the poset: `ℤ/nᵤ` on each object, restriction `x ↦ r·x` along `v ≤ u`. -/
structure Cyclic where
  modulus : List (Nat × Nat)
  mult : List ((Nat × Nat) × Nat)

namespace Cyclic

def n (A : Cyclic) (u : Nat) : Nat := (A.modulus.lookup u).getD 0
def r (A : Cyclic) (u v : Nat) : Nat := (A.mult.lookup (u, v)).getD 0
def res (A : Cyclic) (u v : Nat) (x : Int) : Int := ((A.r u v : Int) * x) % (A.n v : Int)

/-- The coefficient law: positive moduli, well-defined homomorphisms, identities and composites. -/
def lawful (A : Cyclic) (P : Site.Poset) : Bool :=
  (P.objects.all fun u => A.n u > 0 && A.r u u % A.n u == 1 % A.n u) &&
  P.objects.all fun u => (P.down u).all fun v =>
    (A.mult.lookup (u, v)).isSome && (A.r u v * A.n u) % A.n v == 0 &&
    (P.down v).all fun w => (A.r v w * A.r u v) % A.n w == A.r u w % A.n w

end Cyclic

/-- The strictly increasing `(k+1)`-tuples of cover positions: `alternating_strict_index_v1`. -/
def strict (m k : Nat) : List (List Nat) := (tuples m k).filter fun t => decide (t.Pairwise (· < ·))

/-- The Čech differential of a `k`-cochain at a strict `(k+1)`-tuple `τ`. -/
def delta (P : Site.Poset) (A : Cyclic) (objs : List Nat) (c : List (List Nat × Int)) (τ : List Nat) : Int :=
  match componentObject P objs τ with
  | none => 0
  | some o =>
    ((List.range τ.length).map fun j =>
      let σ := τ.eraseIdx j
      let so := (componentObject P objs σ).getD o
      (if j % 2 == 0 then (1 : Int) else -1) * A.res so o ((c.lookup σ).getD 0)).sum % (A.n o : Int)

inductive CocycleVerdict where
  | cocycle
  | suppliedCoboundary
  | nonzeroDifferential (at_ : List Nat) (value : Int)
  | residual (at_ : List Nat) (value : Int)
  deriving DecidableEq, Repr

def residualAt (P : Site.Poset) (A : Cyclic) (objs : List Nat) (c b : List (List Nat × Int)) (σ : List Nat) : Int :=
  ((c.lookup σ).getD 0 - delta P A objs b σ) % (A.n ((componentObject P objs σ).getD 0) : Int)

/-- ALG-023: the cocycle condition of a `k`-cochain, or the residual of a supplied primitive. The five questions
it must not merge — matching, cocycle, class, derived comparison, non-abelian `H¹` — are refused when asked. -/
@[gaimua_req "GM-ALG-044"]
def checkCocycle (S : Site.FinSite) (A : Cyclic) (objs : List Nat) (k : Nat) (c : List (List Nat × Int))
    (primitive : Option (List (List Nat × Int))) (asks : List String) : R CocycleVerdict := do
  need (asks.all (· == "cocycle")) "F-SIT-FIVE-COLLAPSED"
    "matching families, cocycle conditions, cohomology classes, derived comparisons and non-abelian first cohomology are separately typed; this routine answers the cocycle question only"
  need (A.lawful S.poset) "F-SIT-COEFFICIENT-LAW" "the coefficient presheaf is not a presheaf of cyclic groups"
  need (decide ((c.map (·.1)).Perm (strict objs.length k))) "F-SIT-COCHAIN-DOMAIN"
    "the cochain is not defined exactly once on every strict tuple of its degree"
  match primitive with
  | some b =>
    need (k > 0 && decide ((b.map (·.1)).Perm (strict objs.length (k - 1)))) "F-SIT-COCHAIN-DOMAIN"
      "the primitive is not defined exactly once on every strict tuple of the degree below"
    match (strict objs.length k).find? (fun σ => residualAt S.poset A objs c b σ != 0) with
    | some σ => pure (.residual σ (residualAt S.poset A objs c b σ))
    | none => pure .suppliedCoboundary
  | none =>
    match (strict objs.length (k + 1)).find? (fun τ => delta S.poset A objs c τ != 0) with
    | some τ => pure (.nonzeroDifferential τ (delta S.poset A objs c τ))
    | none => pure .cocycle

/-- A `cocycle` verdict: the differential vanishes at every strict tuple of the degree above. -/
@[gaimua_req "GM-ALG-044"]
theorem checkCocycle_sound (S : Site.FinSite) (A : Cyclic) (objs : List Nat) (k : Nat) (c : List (List Nat × Int))
    (asks : List String) (h : checkCocycle S A objs k c none asks = .ok .cocycle) :
    ∀ τ ∈ strict objs.length (k + 1), delta S.poset A objs c τ = 0 := by
  unfold checkCocycle at h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  simp only at h
  split at h
  · simp [pure, Except.pure] at h
  · rename_i hn
    intro τ hτ
    have := List.find?_eq_none.mp hn τ hτ
    simpa using this

/-- A `suppliedCoboundary` verdict: the cochain equals the differential of the primitive at every strict tuple. -/
@[gaimua_req "GM-ALG-044"]
theorem checkCocycle_coboundary (S : Site.FinSite) (A : Cyclic) (objs : List Nat) (k : Nat)
    (c b : List (List Nat × Int)) (asks : List String)
    (h : checkCocycle S A objs k c (some b) asks = .ok .suppliedCoboundary) :
    ∀ σ ∈ strict objs.length k, residualAt S.poset A objs c b σ = 0 := by
  unfold checkCocycle at h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  simp only at h
  obtain ⟨-, h⟩ := need_bind_ok h
  split at h
  · simp [pure, Except.pure] at h
  · rename_i hn
    intro σ hσ
    have := List.find?_eq_none.mp hn σ hσ
    simpa using this

/-! ## Property descent, per property and per topology (`[GM-SIT-016]`) -/

structure PropertyDescent where
  property : String
  topology : String
  descends : String
  hypotheses : List String

/-- A descent result is applied only to its own property, in its own topology, and only once established. -/
@[gaimua_req "GM-SIT-016"]
def applyPropertyDescent (r : PropertyDescent) (property topology : String) : R Unit := do
  need (r.topology == topology) "F-DSC-TOPOLOGY-TRANSFER"
    s!"descent of {r.property} is recorded for the {r.topology} topology, not for {topology}"
  need (r.property == property) "F-DSC-TOPOLOGY-TRANSFER" s!"the record is about {r.property}, not {property}"
  need (r.descends == "Established") "F-DSC-THEOREM-UNCITED" s!"descent of {r.property} is {r.descends}"

@[gaimua_req "GM-SIT-016"]
theorem applyPropertyDescent_ok (r : PropertyDescent) (p t : String) (h : applyPropertyDescent r p t = .ok ()) :
    r.topology = t ∧ r.property = p ∧ r.descends = "Established" := by
  unfold applyPropertyDescent at h
  obtain ⟨h1, h⟩ := need_bind_ok h
  obtain ⟨h2, h⟩ := need_bind_ok h
  have h3 := need_ok h
  simp only [beq_iff_eq] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-! ## The earliest failed gate (`[GM-SIT-039]`, `[GM-SIT-040]`) -/

def gates : List String := ["formation", "coverage", "comparison", "cocycle", "effectivity"]
def cohomologicalLabels : List String := ["H1", "cohomological", "ObstructionClass", "CechClass"]
def levels : List String := ["underlying-object", "equipped-object", "chosen-trivialisation"]

/-- An obstruction report names its earliest failed gate and the structural level of the obstructed object; a
formation, coverage or comparison failure is never reported under a cohomological label. -/
@[gaimua_req "GM-SIT-039" "GM-SIT-040"]
def judgeObstructionReport (gate label level : String) : R Unit := do
  need (gates.contains gate) "F-DSC-OBSTRUCTION-UNLOCATED" "the report names its earliest failed gate"
  need (levels.contains level) "F-DSC-LEVEL-UNNAMED"
    "the obstructed object is named at its structural level: underlying-object, equipped-object or chosen-trivialisation"
  need (gate == "effectivity" || !cohomologicalLabels.contains label) "F-DSC-GATE-RELABELLED"
    s!"a {gate} failure is reported under the cohomological label {label}"

@[gaimua_req "GM-SIT-039"]
theorem obstructionReport_label (g l v : String) (h : judgeObstructionReport g l v = .ok ())
    (hl : l ∈ cohomologicalLabels) : g = "effectivity" := by
  unfold judgeObstructionReport at h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  have h3 := need_ok h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h3
  rcases h3 with e | e
  · exact e
  · have : cohomologicalLabels.contains l = true := List.contains_iff_mem.mpr hl
    simp_all

/-! ## Bounded hypercover obligations (ALG-026, `[GM-ALG-047]`) and refinement proposals (ALG-025) -/

/-- ALG-026: the matching-cover obligations through degree `n`, all open, and the residual above it. -/
@[gaimua_req "GM-ALG-047"]
def hypercoverObligations (n : Nat) (claim : Option String) : R (List String × String) := do
  need (claim != some "Hypercover") "F-SIT-PREFIX-AS-HYPERCOVER"
    s!"a simplicial prefix through degree {n} is not a hypercover"
  need (claim != some "Hyperdescent") "F-SIT-DEGREE-ZERO-AS-HYPERDESCENT"
    "a degree-zero cover passing its checks is not hyperdescent"
  pure ((List.range (n + 1)).map (fun k => s!"matching-object cover in degree {k}: open"),
    s!"every degree above {n}: open")

/-- ALG-025 is heuristic: its candidates are a search proposal, never removal, recertification or repair. -/
@[gaimua_req "GM-ALG-046"]
def refinementReport (reading : String) : R Unit :=
  need (reading == "SearchProposal") "F-SIT-REFINEMENT-AS-REPAIR"
    s!"ranked refinement candidates are a search proposal; '{reading}' is refused"

/-! ## JSON -/

def ratOf (j : Json) : Option Rat :=
  match j with
  | .int i => some i
  | .arr [.int n, .int d] => if d == 0 then none else some ((n : Rat) / d)
  | _ => none

def ratJ (q : Rat) : Json := .arr [.int q.num, .int q.den]

def datumOf (j : Json) : Datum :=
  ⟨Site.natList ((j.get? "charts").getD .null),
   (Site.arrOf ((j.get? "comparisons").getD .null)).filterMap (fun c => do
      pure ⟨← (c.get? "i").bind Site.natOf, ← (c.get? "j").bind Site.natOf, ← (c.get? "value").bind ratOf⟩),
   (Site.arrOf ((j.get? "triples").getD .null)).filterMap (fun t =>
      match Site.natList t with
      | [a, b, c] => some (a, b, c)
      | _ => none),
   j.getStr? "orientation", j.getStr? "choice_level"⟩

end GaiMua.Descent
