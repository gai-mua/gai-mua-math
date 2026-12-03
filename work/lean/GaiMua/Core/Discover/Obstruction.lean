module

public import GaiMua.Core.Kernel.LinAlg
public import GaiMua.Req

/-!
# The typed obstruction and the generation space it determines (M4-3; M4-PLAN §1.3, extension TGD)

The discovery loop is driven by failures, and only by certified ones. A failure that a checker of ring R1 accepted
is an **obstruction** of one of twelve kinds, each with the theorem that makes it sound and the layer or system that
certifies it (`certifier`, `layer`). The kind determines what the engine may do next: its **generation space**
(`space`), a list of actions, each with the theorem that says what it achieves (`Action.theorem`). Nothing else
triggers generation: a diagnostic — what Lean said about one refused candidate — determines no action
(`Trigger.actions`, `diagnostic_generates_nothing`), and every action of a trigger is in the space of a certified
kind (`actions_in_space`).

The table is §1.3 of the plan. The new theorems of the actions are in this directory: `refine_separates`,
`enrich_separates`, `determines_sound` (`Separate`), `term_algebraic`, `b_sound` (`Corr`), `geometric_transport`,
`regular_transport`, `descend_obligation_sound` (`Logic`), `deviation_sound`, `bc_fibreProduct` (`BaseChange`),
`language_gap_sound` (`Corr`), and `twist_sound` below; the others are those of the
method calculus and of the layers.

**The twist** (`twist_sound`). A nonzero class `b` of the obstruction head — an edge datum no vertex assignment
reproduces (`GaiMua.Obstruction.head_sound`) — classifies an extension `0 → F → E → ℚ → 0`: adjoin one vertex
coordinate whose coboundary is `b`. In the extension the datum is reproduced exactly, by the assignment that is zero
on `F` and `1` on the new coordinate. This is the finite, linear form of "construct the object the class classifies";
in the arithmetic world of K2 it is the adjunction of a square root.
-/

@[expose] public section

namespace GaiMua.Discover

open GaiMua.LinAlg

/-- The twelve kinds of certified obstruction. -/
inductive ObsKind where
  | cechClass | relative | notSeparated | span | roleGap | barrier | refutation | holonomy | refinementUseless
  | forcingFailure | beckChevalley | languageGap
  deriving DecidableEq, Repr

/-- The generation actions. -/
inductive Action where
  | twist | changeCover | extendDomain | modifySection | refineCover | enrichStalk | descendFromPieces
  | newGenerator | substituteSearch | riseSea | switchSkeleton | remedyStep | amplify | narrowScope
  | otherWorld | trivialisingCover | monodromyInvariant | changeTopology | changeInvariant | decomposeBySupport
  | changeMorphism | addBaseChange | forgeDefinition
  deriving DecidableEq, Repr

namespace ObsKind

def all : List ObsKind :=
  [cechClass, relative, notSeparated, span, roleGap, barrier, refutation, holonomy, refinementUseless,
    forcingFailure, beckChevalley, languageGap]

def ofString : String → Option ObsKind
  | "cech-class" => some cechClass
  | "relative" => some relative
  | "not-separated" => some notSeparated
  | "span" => some span
  | "role-gap" => some roleGap
  | "barrier" => some barrier
  | "refutation" => some refutation
  | "holonomy" => some holonomy
  | "refinement-useless" => some refinementUseless
  | "forcing-failure" => some forcingFailure
  | "beck-chevalley" => some beckChevalley
  | "language-gap" => some languageGap
  | _ => none

/-- The theorem that makes an obstruction of the kind sound. -/
def certifier : ObsKind → String
  | cechClass => "GaiMua.Obstruction.head_sound"
  | relative => "GaiMua.Relative.relative_obstruction_sound"
  | notSeparated => "GaiMua.Attack.localInvariant_sound"
  | span => "GaiMua.Attack.span_sound"
  | roleGap => "GaiMua.Method.gap_iff"
  | barrier => "GaiMua.Method.assess_barrier_sound"
  | refutation => "the kernel's check of a proof of the negation"
  | holonomy => "GaiMua.Descent.holonomy_obstructs"
  | refinementUseless => "GaiMua.Discover.refinement_useless_sound; GaiMua.Glue.inert_sound"
  | forcingFailure => "GaiMua.Logic.forces_iff_mem"
  | beckChevalley => "GaiMua.Discover.deviation_sound"
  | languageGap => "GaiMua.Discover.language_gap_sound"

/-- The layer of the tower, or the system, that certifies it. -/
def layer : ObsKind → String
  | cechClass | relative => "L5"
  | notSeparated | span | refutation => "local attack (R1 checkers)"
  | roleGap | barrier => "method calculus (E1, E3)"
  | holonomy => "L7"
  | refinementUseless => "L3"
  | forcingFailure => "L6"
  | beckChevalley => "L8"
  | languageGap => "GMLS"

/-- **The generation space of a kind** (M4-PLAN §1.3). -/
def space : ObsKind → List Action
  | cechClass => [.twist, .changeCover]
  | relative => [.extendDomain, .modifySection]
  | notSeparated => [.refineCover, .enrichStalk]
  | span => [.descendFromPieces, .newGenerator]
  | roleGap => [.substituteSearch, .riseSea, .switchSkeleton]
  | barrier => [.remedyStep, .amplify, .switchSkeleton]
  | refutation => [.narrowScope, .otherWorld]
  | holonomy => [.trivialisingCover, .monodromyInvariant]
  | refinementUseless => [.changeTopology, .changeInvariant]
  | forcingFailure => [.decomposeBySupport]
  | beckChevalley => [.changeMorphism, .addBaseChange]
  | languageGap => [.forgeDefinition]

end ObsKind

/-- The theorem that says what an action achieves. -/
def Action.theorem : Action → String
  | .twist => "GaiMua.Discover.twist_sound"
  | .changeCover | .trivialisingCover => "GaiMua.Context.covers_union"
  | .extendDomain | .modifySection => "GaiMua.Relative.relative_obstruction_sound"
  | .refineCover => "GaiMua.Discover.refine_separates"
  | .enrichStalk => "GaiMua.Discover.enrich_separates"
  | .descendFromPieces | .newGenerator => "GaiMua.Discover.term_algebraic"
  | .substituteSearch => "GaiMua.Method.plan_roles"
  | .riseSea | .changeMorphism => "GaiMua.Discover.geometric_transport"
  | .switchSkeleton => "GaiMua.Method.Skeleton.sound"
  | .remedyStep | .amplify => "GaiMua.Method.assess_barrier_sound"
  | .narrowScope | .otherWorld => "the kernel's check"
  | .monodromyInvariant => "GaiMua.Descent.holonomy_transport"
  | .changeTopology => "GaiMua.Discover.real_place_separates; GaiMua.Discover.descend_obligation_sound"
  | .changeInvariant => "GaiMua.Discover.enrich_separates"
  | .decomposeBySupport => "GaiMua.Discover.topForced_iff"
  | .addBaseChange => "GaiMua.Discover.bc_fibreProduct"
  | .forgeDefinition => "GaiMua.Discover.admit_sound"

/-- What may trigger generation: a certified obstruction (its kind and the digest of the accepted certificate) or a
diagnostic. -/
inductive Trigger where
  | certified (k : ObsKind) (digest : String)
  | diagnostic (message : String)

/-- The actions a trigger determines. -/
def Trigger.actions : Trigger → List Action
  | .certified k _ => k.space
  | .diagnostic _ => []

/-- **A diagnostic generates nothing.** -/
@[gaimua_req "GM-TGD-006"]
theorem diagnostic_generates_nothing (m : String) : (Trigger.diagnostic m).actions = [] := rfl

/-- **Every action of a trigger lies in the generation space of a certified kind.** -/
@[gaimua_req "GM-TGD-006"]
theorem actions_in_space (t : Trigger) (a : Action) (h : a ∈ t.actions) :
    ∃ k d, t = .certified k d ∧ a ∈ k.space := by
  cases t with
  | certified k d => exact ⟨k, d, rfl, h⟩
  | diagnostic m => simp [Trigger.actions] at h

/-- **Every certified kind has a nonempty generation space.** -/
@[gaimua_req "GM-TGD-006"]
theorem space_nonempty : ∀ k ∈ ObsKind.all, k.space ≠ [] := by decide

/-! ## The twist -/

/-- The extension of a coboundary by one vertex coordinate whose coboundary is `b`. -/
def extendBy (δ : Mat) (b : Vec) : Mat := List.zipWith (fun r x => r ++ [x]) δ b

theorem dot_append_single : ∀ (r z : Vec) (x c : Rat), r.length = z.length → dot (r ++ [x]) (z ++ [c]) = dot r z + x * c
  | [], [], x, c, _ => by simp [dot]; grind
  | a :: r, b :: z, x, c, h => by
    simp only [List.cons_append, dot, List.length_cons, Nat.add_right_cancel_iff] at h ⊢
    rw [dot_append_single r z x c h]; grind
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

/-- **The twist reproduces the class.** In the extension of `δ` by `b`, the assignment zero on the old coordinates
and `1` on the new one has coboundary exactly `b`. -/
@[gaimua_req "GM-TGD-006"]
theorem twist_sound (δ : Mat) (n : Nat) (b : Vec) (hrows : ∀ r ∈ δ, r.length = n) (hb : b.length = δ.length) :
    mulVec (extendBy δ b) (zeros n ++ [1]) = b := by
  induction δ generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons _ _ => simp at hb
  | cons r δ ih =>
    cases b with
    | nil => simp at hb
    | cons x b =>
      simp only [extendBy, List.zipWith_cons_cons, mulVec, List.map_cons] at ih ⊢
      have hr : r.length = (zeros n).length := by simp [zeros, hrows r (by simp)]
      rw [dot_append_single r (zeros n) x 1 hr, dot_comm, dot_zeros]
      refine List.cons_eq_cons.mpr ⟨by grind, ?_⟩
      exact ih b (fun r' h' => hrows r' (by simp [h'])) (by simpa using hb)

/-- The control: on the oriented triangle `0 → 1 → 2 → 0`, the datum `(1, 0, 0)` has nonzero circulation and no
vertex assignment reproduces it; after the twist the assignment `(0, 0, 0, 1)` does. -/
@[gaimua_req "GM-TGD-006"]
theorem twist_triangle :
    mulVec (extendBy [[-1, 1, 0], [0, -1, 1], [1, 0, -1]] [1, 0, 0]) [0, 0, 0, 1] = [1, 0, 0] := by decide +kernel

end GaiMua.Discover
