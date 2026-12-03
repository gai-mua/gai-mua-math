module

public import GaiMua.Req

/-!
# AURORA-K0: syntax ([S01, Vol. III, §70.5], Chapter 71)

The three syntactic categories of K0 — the nine sort formers, the ten term constructors and the seven receipt
subjects — are the constructors of one inductive type `Expr`, and `Expr.kind` assigns each its category; an expression
is well-kinded when every argument has the category its position requires (`Expr.wk`). Opaque references (law
bundles, predicates, data, receipts, events, observation interfaces, history heads) are `Ref`s: compared, never opened.

Substitution is the structural replacement of a variable by a term of [S01, Vol. III, §70.10.1, pp. 9417–9418]: there
are no binders in terms, so capture avoidance is exact replacement; references are not entered.
-/

@[expose] public section

namespace GaiMua.K0

abbrev Ref := String

inductive Expr where
  -- the nine sort formers (§70.5.1)
  | univ (i : Nat)
  | worldS (i : Nat)
  | speciesS (w : Expr)
  | manifS (w s : Expr)
  | transS (x y : Expr)
  | histS (x : Expr)
  | witnessS (p : Expr)
  | idS (a x y : Expr)
  | compEqS (a : Expr) (k : Ref) (x y : Expr)
  -- the ten term constructors (§70.5.2)
  | var (x : String)
  | world (i : Nat) (l : Ref)
  | species (w : Expr) (p : Ref)
  | manif (w s : Expr) (d r h : Ref)
  | transport (x y : Expr) (r : Ref)
  | histEmpty (x : Expr)
  | histExtend (h : Expr) (e : Ref)
  | witness (p : Expr) (r : Ref)
  | refl (a t : Expr)
  | compression (a : Expr) (k : Ref) (x y : Expr)
  -- the seven receipt subjects (§70.5.3)
  | lawAdm (i : Nat) (l : Ref)
  | specPredAdm (w : Expr) (p : Ref)
  | member (d : Ref) (w s : Expr)
  | transAdm (x y : Expr)
  | equivalent (a x y : Expr)
  | compAuth (a x y : Expr) (r o hx hy : Ref)
  | eventAdm (x : Expr) (e : Ref)
  deriving DecidableEq, Repr

inductive Kind where
  | sort | term | prop
  deriving DecidableEq, Repr

namespace Expr

def kind : Expr → Kind
  | univ _ | worldS _ | speciesS _ | manifS _ _ | transS _ _ | histS _ | witnessS _ | idS _ _ _ | compEqS _ _ _ _ => .sort
  | var _ | world _ _ | species _ _ | manif _ _ _ _ _ | transport _ _ _ | histEmpty _ | histExtend _ _ | witness _ _
  | refl _ _ | compression _ _ _ _ => .term
  | lawAdm _ _ | specPredAdm _ _ | member _ _ _ | transAdm _ _ | equivalent _ _ _ | compAuth _ _ _ _ _ _ _
  | eventAdm _ _ => .prop

/-- Well-kindedness: each argument has the category its position requires. -/
def wk : Expr → Bool
  | univ _ | worldS _ | var _ | world _ _ | lawAdm _ _ => true
  | speciesS w | histS w | histEmpty w | specPredAdm w _ | eventAdm w _ => w.kind == .term && w.wk
  | manifS w s | transS w s | transAdm w s | member _ w s | manif w s _ _ _ | transport w s _ =>
    w.kind == .term && s.kind == .term && w.wk && s.wk
  | witnessS p | witness p _ => p.kind == .prop && p.wk
  | idS a x y | compEqS a _ x y | equivalent a x y | compression a _ x y | compAuth a x y _ _ _ _ =>
    a.kind == .sort && x.kind == .term && y.kind == .term && a.wk && x.wk && y.wk
  | species w _ => w.kind == .term && w.wk
  | histExtend h _ => h.kind == .term && h.wk
  | refl a t => a.kind == .sort && t.kind == .term && a.wk && t.wk

/-- The variables occurring in an expression. -/
def vars : Expr → List String
  | univ _ | worldS _ | world _ _ | lawAdm _ _ => []
  | var x => [x]
  | speciesS w | histS w | histEmpty w | witnessS w | witness w _ | species w _ | histExtend w _ | specPredAdm w _
  | eventAdm w _ => w.vars
  | manifS w s | transS w s | manif w s _ _ _ | transport w s _ | refl w s | transAdm w s | member _ w s =>
    w.vars ++ s.vars
  | idS a x y | compEqS a _ x y | compression a _ x y | equivalent a x y | compAuth a x y _ _ _ _ =>
    a.vars ++ x.vars ++ y.vars

/-- Substitution `e[u/x]` (§70.10.1): exact replacement of the variable; references are never rewritten. -/
def subst (x : String) (u : Expr) : Expr → Expr
  | var y => if y == x then u else var y
  | univ i => univ i
  | worldS i => worldS i
  | world i l => world i l
  | lawAdm i l => lawAdm i l
  | speciesS w => speciesS (subst x u w)
  | histS w => histS (subst x u w)
  | histEmpty w => histEmpty (subst x u w)
  | witnessS p => witnessS (subst x u p)
  | witness p r => witness (subst x u p) r
  | species w p => species (subst x u w) p
  | histExtend h e => histExtend (subst x u h) e
  | specPredAdm w p => specPredAdm (subst x u w) p
  | eventAdm w e => eventAdm (subst x u w) e
  | manifS w s => manifS (subst x u w) (subst x u s)
  | transS a b => transS (subst x u a) (subst x u b)
  | manif w s d r h => manif (subst x u w) (subst x u s) d r h
  | transport a b r => transport (subst x u a) (subst x u b) r
  | refl a t => refl (subst x u a) (subst x u t)
  | transAdm a b => transAdm (subst x u a) (subst x u b)
  | member d w s => member d (subst x u w) (subst x u s)
  | idS a s t => idS (subst x u a) (subst x u s) (subst x u t)
  | compEqS a k s t => compEqS (subst x u a) k (subst x u s) (subst x u t)
  | compression a k s t => compression (subst x u a) k (subst x u s) (subst x u t)
  | equivalent a s t => equivalent (subst x u a) (subst x u s) (subst x u t)
  | compAuth a s t r o hx hy => compAuth (subst x u a) (subst x u s) (subst x u t) r o hx hy

/-- Substituting for a variable that does not occur changes nothing. -/
theorem subst_fresh (x : String) (u : Expr) : ∀ e : Expr, x ∉ e.vars → subst x u e = e := by
  intro e
  induction e with
  | var y =>
    intro h
    simp only [vars, List.mem_singleton] at h
    simp only [subst]
    split
    · rename_i hy; exact absurd (beq_iff_eq.mp hy).symm h
    · rfl
  | _ => intro h; simp_all [vars, subst]

end Expr

end GaiMua.K0
