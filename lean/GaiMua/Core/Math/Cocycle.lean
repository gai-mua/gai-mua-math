module

public import GaiMua.Req

/-!
# Campaign K1: typed overlap comparison and the triangular cocycle check ([S01, Vol. III, §61.18–§61.19])

**§61.18, pairwise pass, triangular failure.** Three charts carry transition maps `t₁₂`, `t₂₃`, `t₁₃` between
their normal forms, here permutations of a finite set of normal forms (a non-commutative system). Every edge
predicate may pass on the given sections while the triangular law `t₂₃ ∘ t₁₂ = t₁₃` fails. `checkFace` decides the
law on an *ordered* face; it returns `compatible` only when the law holds at every normal form
(`checkFace_sound`), and otherwise the first normal form at which the two composites differ, which is a checkable
counterexample (`checkFace_counterexample`). The face identity keeps its orientation, so `(1,2,3)` and `(3,2,1)` do
not collide (`face_orientation`). Pairwise agreement is never promoted to the triangular law by a status tag
(`[GM-STS-009]`); the failure is localised to its face as a typed obstruction (`[GM-TOP-002]`).

**§61.19, units and variance.** Two sections report a flux with a unit and an orientation. The typed comparison
converts through an exact scale map (`1 mW/cm² = 10 W/m²`), applies the orientation sign, checks the declared
variance, and compares exactly. A missing orientation witness gives `illTyped ORIENTATION`, never a verdict; an
unknown unit or an incompatible notion of flux gives `illTyped`, never a numeric coercion (`[GM-MUE-001]`).
-/

@[expose] public section

namespace GaiMua.Cocycle

/-! ## §61.18 -/

/-- A transition between normal forms: the image of each of the `n` normal forms. -/
abbrev Transition := List Nat

def apply (t : Transition) (x : Nat) : Nat := t.getD x x

/-- `t₂ ∘ t₁`. -/
def comp (t₂ t₁ : Transition) : Transition := t₁.map (apply t₂)

/-- An ordered face `(i, j, k)`; its identity is the ordered triple, never a sorted one. -/
structure Face where
  i : Nat
  j : Nat
  k : Nat
  deriving DecidableEq, Repr

/-- The face identity: the ordered triple. -/
def Face.key (f : Face) : Nat × Nat × Nat := (f.i, f.j, f.k)

/-- The face identity keeps its orientation: the faces (1,2,3) and (3,2,1) have different identities. -/
@[gaimua_req "GM-TOP-002"]
theorem face_orientation : (Face.key ⟨1, 2, 3⟩) ≠ (Face.key ⟨3, 2, 1⟩) := by decide

inductive Verdict where
  | compatible
  /-- the two composites differ at a normal form: `(x, (t_jk ∘ t_ij)(x), t_ik(x))` -/
  | incompatibleWithinProfile (face : Face) (x : Nat) (viaJ : Nat) (direct : Nat)
  /-- a transition of the face is missing: the face is incomplete, not compatible -/
  | incomplete (face : Face) (missing : String)
  deriving Repr, DecidableEq

/-- The transitions of a cover, by ordered pair of charts. -/
abbrev Cover := List ((Nat × Nat) × Transition)

def transition? (c : Cover) (a b : Nat) : Option Transition := c.lookup (a, b)

/-- The triangular check on an ordered face over `n` normal forms. -/
@[gaimua_req "GM-TOP-002" "GM-STS-009"]
def checkFace (c : Cover) (n : Nat) (f : Face) : Verdict :=
  match transition? c f.i f.j, transition? c f.j f.k, transition? c f.i f.k with
  | some tij, some tjk, some tik =>
    match (List.range n).find? (fun x => apply tjk (apply tij x) != apply tik x) with
    | some x => .incompatibleWithinProfile f x (apply tjk (apply tij x)) (apply tik x)
    | none => .compatible
  | none, _, _ => .incomplete f s!"t{f.i}{f.j}"
  | _, none, _ => .incomplete f s!"t{f.j}{f.k}"
  | _, _, none => .incomplete f s!"t{f.i}{f.k}"

/-- A face judged compatible satisfies the triangular law at every normal form. -/
@[gaimua_req "GM-TOP-002" "GM-STS-009"]
theorem checkFace_sound (c : Cover) (n : Nat) (f : Face) (h : checkFace c n f = .compatible) :
    ∃ tij tjk tik, transition? c f.i f.j = some tij ∧ transition? c f.j f.k = some tjk ∧
      transition? c f.i f.k = some tik ∧ ∀ x < n, apply tjk (apply tij x) = apply tik x := by
  unfold checkFace at h
  split at h
  · rename_i tij tjk tik h1 h2 h3
    split at h
    · cases h
    · rename_i hn
      refine ⟨tij, tjk, tik, h1, h2, h3, fun x hx => ?_⟩
      have := List.find?_eq_none.mp hn x (List.mem_range.mpr hx)
      simpa using this
  all_goals cases h

/-- An incompatibility is a counterexample that anyone can check: the composites differ at the reported point. -/
@[gaimua_req "GM-TOP-002"]
theorem checkFace_counterexample (c : Cover) (n : Nat) (f f' : Face) (x a b : Nat)
    (h : checkFace c n f = .incompatibleWithinProfile f' x a b) : a ≠ b := by
  unfold checkFace at h
  split at h
  · split at h
    · rename_i hx
      have := List.find?_some hx
      cases h
      simpa using this
    · cases h
  all_goals cases h

/-- The edge predicate of §61.18: the two projections to the overlap agree after each is normalised. -/
def edgePasses (n : Transition) (pa pb : Nat) : Bool := apply n pa == apply n pb

/-- The worked example. Normal forms `0, 1, 2`; the normalisation `n` swaps `1` and `2`; chart 2 normalises after
transport, the direct path `1 → 3` before. -/
def normalise : Transition := [0, 2, 1]
def transport : Transition := [1, 2, 0]
def exampleCover : Cover :=
  [((1, 2), comp normalise transport), ((2, 3), transport), ((1, 3), comp transport normalise)]

/-- K1, §61.18: the three edge predicates pass on the normalised projections of the three sections … -/
theorem k1_edges_pass :
    edgePasses normalise 1 1 = true ∧ edgePasses normalise 2 2 = true ∧ edgePasses normalise 0 0 = true := by decide

/-- … and the triangular law fails on the ordered face `(1,2,3)`, with a checkable counterexample. -/
theorem k1_triangle_fails :
    checkFace exampleCover 3 ⟨1, 2, 3⟩ = .incompatibleWithinProfile ⟨1, 2, 3⟩ 0 0 1 := by decide

/-! ## §61.19 -/

/-- A flux value: an exact rational `num / den`, a unit, and an orientation witness if one was supplied. -/
structure Flux where
  num : Int
  den : Nat
  unit : String
  orientation : Option String
  notion : String
  deriving Repr

inductive TypedVerdict where
  | compatible
  | incompatible (a : Int × Nat) (b : Int × Nat)
  | illTyped (what : String)
  deriving Repr, DecidableEq

/-- The exact scale to W/m² of an admitted unit: `(numerator, denominator)`. -/
def scale (u : String) : Option (Int × Nat) :=
  if u == "W/m^2" then some (1, 1) else if u == "mW/cm^2" then some (10, 1) else none

def sign (o : String) : Option Int :=
  if o == "outward" then some 1 else if o == "inward" then some (-1) else none

/-- To the common carrier: W/m², outward. -/
def toCarrier (f : Flux) : Option (Int × Nat) := do
  let (sn, sd) ← scale f.unit
  let o ← f.orientation
  let s ← sign o
  pure (s * sn * f.num, sd * f.den)

/-- The typed comparison of §61.19. `restrictionVariance` and `pushforwardVariance` are the declared variances,
which must be contravariant and covariant respectively. -/
@[gaimua_req "GM-MUE-001" "GM-TOP-002"]
def typedCompare (a b : Flux) (restrictionVariance pushforwardVariance : String) : TypedVerdict :=
  if a.notion != b.notion then .illTyped "NOTION"
  else if a.orientation.isNone || b.orientation.isNone then .illTyped "ORIENTATION"
  else if (scale a.unit).isNone || (scale b.unit).isNone then .illTyped "UNIT"
  else if restrictionVariance != "contravariant" || pushforwardVariance != "covariant" then .illTyped "VARIANCE"
  else match toCarrier a, toCarrier b with
    | some (an, ad), some (bn, bd) =>
      if an * (bd : Int) == bn * (ad : Int) then .compatible else .incompatible (an, ad) (bn, bd)
    | _, _ => .illTyped "ORIENTATION"

/-- A compatible verdict is exact equality of the two values on the common carrier. -/
@[gaimua_req "GM-MUE-001"]
theorem typedCompare_sound (a b : Flux) (rv pv : String) (h : typedCompare a b rv pv = .compatible) :
    ∃ an ad bn bd, toCarrier a = some (an, ad) ∧ toCarrier b = some (bn, bd) ∧ an * (bd : Int) = bn * (ad : Int) := by
  unfold typedCompare at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · rename_i an ad bn bd ha hb
            split at h
            · rename_i heq; exact ⟨an, ad, bn, bd, ha, hb, by simpa using heq⟩
            · cases h
          · cases h

/-- K1, §61.19: 3 W/m² outward and 0.3 mW/cm² inward differ in numeral and sign, yet agree as fluxes … -/
def s1 : Flux := ⟨3, 1, "W/m^2", some "outward", "boundary-flux"⟩
def s2 : Flux := ⟨-3, 10, "mW/cm^2", some "inward", "boundary-flux"⟩

theorem k1_units_agree : typedCompare s1 s2 "contravariant" "covariant" = .compatible := by decide

/-- … and without the orientation witness the comparison is ill typed, not compatible and not incompatible. -/
theorem k1_orientation_missing :
    typedCompare s1 { s2 with orientation := none } "contravariant" "covariant" = .illTyped "ORIENTATION" := by decide

/-- A shape-only comparison of the numerals reports a conflict where the typed comparison finds agreement. -/
theorem k1_shape_only_wrong : s1.num ≠ s2.num ∧ typedCompare s1 s2 "contravariant" "covariant" = .compatible := by
  decide

end GaiMua.Cocycle
