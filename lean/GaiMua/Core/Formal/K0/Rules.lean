module

public import GaiMua.Core.Formal.K0.Syntax

/-!
# AURORA-K0: contexts and the declarative rules ([S01, Vol. III, §§70.6–70.8], Chapter 71)

A context is a finite ordered list of declarations `x : A` and receipt entries `r supports P`, extended on the right
(§70.6). The rules are those of §§70.6–70.8, under the reading of the edition's own checker (§70.17,
`requireReceipt(Gamma, P, …)`): a premise "`Γ, r supports P` ctx" with conclusion context `Γ, r supports P` is read
as "the context is well formed and contains `r supports P`". The literal reading — the receipt as the last entry —
is mechanised separately in `GaiMua.Core.Formal.K0.Literal`, with what it changes.

Three things the source leaves to its boundary are parameters of the edition (`Edition`): the maximum level, the
receipt policy (`bound r P`: the external adapter binds receipt `r` to the exact statement `P`), and the history-head
resolution of §70.7 (`histSubject h w s d`: the head `h` resolves to the subject tuple `(w, s, d)`).

Two rules the source does not print are supplied, and are recorded for S3.5: `witness(P, r) : Witness(P)` when
`r supports P` is in the context, and the formation of the sorts `Trans`, `Hist`, `Witness`, `CompEq` from the typing
of their arguments (the source gives the term rules that produce inhabitants of these sorts and no sort rule).
-/

@[expose] public section

namespace GaiMua.K0

open Expr

inductive Entry where
  | decl (x : String) (a : Expr)
  | rcpt (r : Ref) (p : Expr)
  deriving DecidableEq, Repr

def Entry.name : Entry → String
  | .decl x _ => x
  | .rcpt r _ => r

abbrev Ctx := List Entry

def Ctx.names (Γ : Ctx) : List String := Γ.map Entry.name

def Ctx.declared (Γ : Ctx) : List String := Γ.filterMap fun | .decl x _ => some x | _ => none

structure Edition where
  maxLevel : Nat
  bound : Ref → Expr → Bool
  histSubject : Ref → Expr → Expr → Ref → Bool

variable (E : Edition)

mutual

/-- `Γ ctx` -/
inductive CtxOk : Ctx → Prop
  | empty : CtxOk []
  | var {Γ : Ctx} {x : String} {a : Expr} : CtxOk Γ → SortOk Γ a → x ∉ Γ.names → CtxOk (Γ ++ [.decl x a])
  | rcpt {Γ : Ctx} {r : Ref} {p : Expr} : CtxOk Γ → p.kind = .prop → (∀ v ∈ p.vars, v ∈ Γ.declared) →
      E.bound r p = true → r ∉ Γ.names → CtxOk (Γ ++ [.rcpt r p])

/-- `Γ ⊢ A sort` -/
inductive SortOk : Ctx → Expr → Prop
  | univ {Γ : Ctx} {i : Nat} : i < E.maxLevel → SortOk Γ (univ i)
  | worldS {Γ : Ctx} {i : Nat} : i < E.maxLevel → SortOk Γ (worldS i)
  | speciesS {Γ : Ctx} {w : Expr} {i : Nat} : HasType Γ w (worldS i) → SortOk Γ (speciesS w)
  | manifS {Γ : Ctx} {w s : Expr} {i : Nat} : HasType Γ w (worldS i) → HasType Γ s (speciesS w) → SortOk Γ (manifS w s)
  | transS {Γ : Ctx} {x y w s w' s' : Expr} : HasType Γ x (manifS w s) → HasType Γ y (manifS w' s') →
      SortOk Γ (transS x y)
  | histS {Γ : Ctx} {x a : Expr} : HasType Γ x a → SortOk Γ (histS x)
  | witnessS {Γ : Ctx} {p : Expr} : p.kind = .prop → (∀ v ∈ p.vars, v ∈ Γ.declared) → SortOk Γ (witnessS p)
  | idS {Γ : Ctx} {a t u : Expr} : SortOk Γ a → HasType Γ t a → HasType Γ u a → SortOk Γ (idS a t u)
  | compEqS {Γ : Ctx} {a t u : Expr} {k : Ref} : SortOk Γ a → HasType Γ t a → HasType Γ u a →
      SortOk Γ (compEqS a k t u)

/-- `Γ ⊢ t : A` -/
inductive HasType : Ctx → Expr → Expr → Prop
  | var {Γ : Ctx} {x : String} {a : Expr} : CtxOk Γ → Entry.decl x a ∈ Γ → HasType Γ (var x) a
  | world {Γ : Ctx} {i : Nat} {l r : Ref} : CtxOk Γ → i < E.maxLevel → Entry.rcpt r (lawAdm i l) ∈ Γ →
      HasType Γ (world i l) (worldS i)
  | species {Γ : Ctx} {w : Expr} {i : Nat} {p r : Ref} : HasType Γ w (worldS i) → Entry.rcpt r (specPredAdm w p) ∈ Γ →
      HasType Γ (species w p) (speciesS w)
  | manif {Γ : Ctx} {w s : Expr} {i : Nat} {d r h : Ref} : HasType Γ w (worldS i) → HasType Γ s (speciesS w) →
      E.histSubject h w s d = true → Entry.rcpt r (member d w s) ∈ Γ → HasType Γ (manif w s d r h) (manifS w s)
  | transport {Γ : Ctx} {x y w s w' s' : Expr} {r : Ref} : HasType Γ x (manifS w s) → HasType Γ y (manifS w' s') →
      Entry.rcpt r (transAdm x y) ∈ Γ → HasType Γ (transport x y r) (transS x y)
  | histEmpty {Γ : Ctx} {x a : Expr} : HasType Γ x a → HasType Γ (histEmpty x) (histS x)
  | histExtend {Γ : Ctx} {h x : Expr} {e r : Ref} : HasType Γ h (histS x) → Entry.rcpt r (eventAdm x e) ∈ Γ →
      HasType Γ (histExtend h e) (histS x)
  | witness {Γ : Ctx} {p : Expr} {r : Ref} : CtxOk Γ → Entry.rcpt r p ∈ Γ → HasType Γ (witness p r) (witnessS p)
  | refl {Γ : Ctx} {a t : Expr} : HasType Γ t a → HasType Γ (refl a t) (idS a t t)
  | compression {Γ : Ctx} {a t u : Expr} {k : Ref} : CompEqJ Γ t u a k → HasType Γ (compression a k t u) (compEqS a k t u)

/-- `Γ ⊢ t ≃_r u : A` (K0-WIT-EQV) -/
inductive WitEqJ : Ctx → Expr → Expr → Expr → Ref → Prop
  | intro {Γ : Ctx} {t u a : Expr} {r : Ref} : HasType Γ t a → HasType Γ u a → Entry.rcpt r (equivalent a t u) ∈ Γ →
      WitEqJ Γ t u a r

/-- `Γ ⊢ t ≅_k u : A` (K0-COMP) -/
inductive CompEqJ : Ctx → Expr → Expr → Expr → Ref → Prop
  | intro {Γ : Ctx} {t u a : Expr} {r k o ht hu : Ref} : WitEqJ Γ t u a r →
      Entry.rcpt k (compAuth a t u r o ht hu) ∈ Γ → CompEqJ Γ t u a k

end

/-- `Γ ⊢ t ≡ u : A` (K0-DEF-REFL, -SYM, -TRANS; no congruence, beta, eta, iota or proof irrelevance). -/
inductive DefEq : Ctx → Expr → Expr → Expr → Prop
  | refl {Γ : Ctx} {t a : Expr} : HasType E Γ t a → DefEq Γ t t a
  | symm {Γ : Ctx} {t u a : Expr} : DefEq Γ t u a → DefEq Γ u t a
  | trans {Γ : Ctx} {t u v a : Expr} : DefEq Γ t u a → DefEq Γ u v a → DefEq Γ t v a

end GaiMua.K0
