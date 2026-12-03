module

public import GaiMua.Core.Math.Finite

/-!
# Chapter 16 and Chapter 61: the six operations as typed signatures with obligations

* **ALG-034** (`[GM-MTH-039]`, `[GM-MTH-040]`, `[GM-ALG-056]`, `[GM-ALG-057]`): an expression is a DAG whose nodes
  are objects or the six operations applied along declared morphisms. Each node is typed by the rules
  `f^* : D(Y) → D(X)`, `Rf_* : D(X) → D(Y)`, `Rf_! : D(X) → D(Y)`, `f^! : D(Y) → D(X)` for `f : X → Y`, and `⊗`,
  `RHom` within one category. The categories carry their coefficient passport — coefficient, universe and
  derived level — and an operation lands only in the category of the other geometry with the same passport; an
  operation the morphism does not offer is unsupported. The result is the typing of every node; nothing is
  evaluated, and a request for a value is refused with the signature and its hypotheses returned.
* **Identities** (`[GM-MTH-079]`, `[GM-MTH-041]`, `[GM-ALG-058]`): an asserted identity whose two sides are not in
  one category is rejected before any source is consulted; otherwise the complete list of hypotheses the identity
  requires is emitted, every goal open, every establishment flag false.
-/

@[expose] public section

namespace GaiMua.SixFunctor

open Finite

structure Category where
  id : String
  geometry : String
  coefficient : String
  univ : String
  level : String
  deriving DecidableEq, Repr

structure Morphism where
  id : String
  source : String
  target : String
  ops : List String

structure Node where
  id : String
  op : String
  morphism : String
  object : String
  args : List String

structure Expr where
  categories : List Category
  morphisms : List Morphism
  objects : List (String × String)
  nodes : List Node
  roots : List String

def passportOf (E : Expr) (c : String) : Option Category := E.categories.find? (·.id == c)

/-- The category with the passport of `c` over the geometry `g`. -/
def transfer (E : Expr) (c : Category) (g : String) : Option Category :=
  E.categories.find? fun d => d.geometry == g && d.coefficient == c.coefficient && d.univ == c.univ &&
    d.level == c.level

/-- The type of one node, given the types of the nodes before it. -/
def typeNode (E : Expr) (typed : List (String × Category)) (n : Node) : R Category :=
  let arg (i : Nat) : R Category :=
    match n.args[i]? with
    | some a => match typed.lookup a with
      | some c => .ok c
      | none => .error ("F-SIX-PASSPORT-ABSENT", s!"node {n.id}: the argument {a} is undeclared or not yet typed (cycle)")
    | none => .error ("F-SIX-PASSPORT-ABSENT", s!"node {n.id}: a missing argument")
  if n.op == "object" then
    match (E.objects.lookup n.object).bind (passportOf E) with
    | some c => .ok c
    | none => .error ("F-SIX-PASSPORT-ABSENT", s!"node {n.id}: the object {n.object} has no category")
  else if n.op == "tensor" || n.op == "rhom" then do
    let a ← arg 0
    let b ← arg 1
    if a == b then pure a else
      throw ("F-SIX-PASSPORT-MISMATCH", s!"node {n.id}: {n.op} of objects of {a.id} and {b.id}")
  else
    match E.morphisms.find? (·.id == n.morphism) with
    | none => .error ("F-SIX-PASSPORT-ABSENT", s!"node {n.id}: the morphism {n.morphism} is undeclared")
    | some f =>
      if !f.ops.contains n.op then .error ("F-SIX-EVALUATOR-ESCAPE", s!"node {n.id}: {n.morphism} does not offer {n.op}")
      else do
        let a ← arg 0
        let (need, land) := if n.op == "pullback" || n.op == "shriek_pullback" then (f.target, f.source)
          else (f.source, f.target)
        if a.geometry != need then
          throw ("F-SIX-PASSPORT-MISMATCH", s!"node {n.id}: wrong variance: {n.op} along {f.id} takes D({need}), not D({a.geometry})")
        match transfer E a land with
        | some c => pure c
        | none => throw ("F-SIX-PASSPORT-MISMATCH",
            s!"node {n.id}: no category over {land} with the coefficient, universe and derived level of {a.id}")

/-- ALG-034: the typing of every node, in order; a node may use only nodes before it, so the graph is acyclic. -/
@[gaimua_req "GM-MTH-039" "GM-MTH-040" "GM-ALG-056" "GM-ALG-057"]
def typeExpr (E : Expr) : R (List (String × Category)) := do
  need (decide (E.nodes.map (·.id)).Nodup) "F-SIX-PASSPORT-ABSENT" "a node is declared twice"
  need (!E.roots.isEmpty && decide E.roots.Nodup) "F-SIX-PASSPORT-ABSENT" "the roots are a non-empty set of nodes"
  let typed ← E.nodes.foldlM (fun acc n => do let c ← typeNode E acc n; pure (acc ++ [(n.id, c)])) []
  need (E.roots.all fun r => (typed.lookup r).isSome) "F-SIX-PASSPORT-ABSENT" "a root is not a node"
  pure typed

/-- `[GM-MTH-039]`: no value is returned for an operation; the request returns the signature and its hypotheses. -/
@[gaimua_req "GM-MTH-039" "GM-ALG-063"]
def requestValue (op : String) : R Unit :=
  .error ("F-SIX-VALUE-RETURNED", s!"{op} has no supported evaluator here; its signature and existence hypotheses are returned instead")

/-- The hypotheses each identity requires (§16.8), every one an open obligation. -/
def hypothesesOf : String → Option (List String)
  | "BaseChange" => some ["the square is cartesian", "f is proper, or g is smooth", "torsion coefficients prime to the residue characteristics"]
  | "ProjectionFormula" => some ["f is proper", "the coefficients are constructible", "the tensor is derived"]
  | "Duality" => some ["f is separated of finite type", "a dualizing object on the base", "the coefficients are constructible", "biduality holds"]
  | "Adjunction" => some ["the unit", "the counit", "the left triangle identity", "the right triangle identity"]
  | _ => none

/-- `[GM-MTH-079]`, `[GM-MTH-041]`, `[GM-ALG-058]`: an identity between two typed sides: rejected before the source
is consulted when the sides differ in category; otherwise its obligations, all open. -/
@[gaimua_req "GM-MTH-079" "GM-MTH-078" "GM-MTH-041" "GM-ALG-058"]
def identityObligations (typed : List (String × Category)) (lhs rhs identity : String) : R (List String) :=
  match typed.lookup lhs, typed.lookup rhs with
  | some a, some b =>
    if a != b then .error ("F-SIX-PASSPORT-MISMATCH",
      s!"the two sides lie in {a.id} and {b.id}: the identity is rejected before any source is consulted")
    else match hypothesesOf identity with
      | some hs => .ok hs
      | none => .error ("F-SIX-THEOREM-INEXACT", s!"no exactly stated theorem is registered for {identity}")
  | _, _ => .error ("F-SIX-PASSPORT-ABSENT", "a side of the identity is not a typed node")

/-- An emitted identity's sides lie in one category. -/
@[gaimua_req "GM-MTH-079" "GM-MTH-078"]
theorem identity_same_category (t : List (String × Category)) (l r i : String) (hs : List String)
    (h : identityObligations t l r i = .ok hs) : ∃ c, t.lookup l = some c ∧ t.lookup r = some c := by
  unfold identityObligations at h
  split at h
  · rename_i a b ha hb
    split at h
    · cases h
    · rename_i he
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at he
      exact ⟨a, ha, by rw [hb, he]⟩
  · cases h

end GaiMua.SixFunctor
