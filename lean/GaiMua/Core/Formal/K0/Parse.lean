module

public import GaiMua.Core.Formal.K0.Syntax

/-!
# AURORA-K0: the concrete grammar parses uniquely (K0-META-001)

The concrete syntax of [S01, Vol. III, §70.11, fragment D2]: explicit constructor names, fixed arities, every
application parenthesised, no precedence. Tokens are those of the lexical layer after the edition's normalisation
(§70.4): a constructor name, a numeral (a level), a reference digest, and the two parentheses.

`print` writes an expression; `parse` reads one, with a bound. The theorem `parse_print` states that the parser reads
back exactly what was printed, whatever follows it; hence `print` is injective (`print_injective`): two distinct
expressions never share a concrete form, and a token sequence parses to at most one expression — the grammar is
unambiguous (K0-META-001, at the token level; the normalisation of Unicode to tokens is the lexical layer's).
-/

@[expose] public section

namespace GaiMua.K0

open Expr

inductive Tok where
  | lp | rp
  | sym (s : String)
  | num (n : Nat)
  | str (s : String)
  deriving DecidableEq, Repr

def Expr.size : Expr → Nat
  | univ _ | worldS _ | var _ | world _ _ | lawAdm _ _ => 1
  | speciesS w | histS w | histEmpty w | witnessS w | witness w _ | species w _ | histExtend w _ | specPredAdm w _
  | eventAdm w _ => w.size + 1
  | manifS w s | transS w s | manif w s _ _ _ | transport w s _ | refl w s | transAdm w s | member _ w s =>
    w.size + s.size + 1
  | idS a x y | compEqS a _ x y | compression a _ x y | equivalent a x y | compAuth a x y _ _ _ _ =>
    a.size + x.size + y.size + 1

def wrap (s : String) (body : List Tok) : List Tok := Tok.lp :: Tok.sym s :: (body ++ [Tok.rp])

def print : Expr → List Tok
  | univ i => wrap "Univ" [.num i]
  | worldS i => wrap "World" [.num i]
  | speciesS w => wrap "Species" (print w)
  | manifS w s => wrap "Manif" (print w ++ print s)
  | transS x y => wrap "Trans" (print x ++ print y)
  | histS x => wrap "Hist" (print x)
  | witnessS p => wrap "Witness" (print p)
  | idS a x y => wrap "Id" (print a ++ print x ++ print y)
  | compEqS a k x y => wrap "CompEq" (print a ++ [.str k] ++ print x ++ print y)
  | var x => wrap "var" [.str x]
  | world i l => wrap "world" [.num i, .str l]
  | species w p => wrap "species" (print w ++ [.str p])
  | manif w s d r h => wrap "manif" (print w ++ print s ++ [.str d, .str r, .str h])
  | transport x y r => wrap "transport" (print x ++ print y ++ [.str r])
  | histEmpty x => wrap "historyEmpty" (print x)
  | histExtend h e => wrap "historyExtend" (print h ++ [.str e])
  | witness p r => wrap "witness" (print p ++ [.str r])
  | refl a t => wrap "refl" (print a ++ print t)
  | compression a k x y => wrap "compression" (print a ++ [.str k] ++ print x ++ print y)
  | lawAdm i l => wrap "LawBundleAdmissible" [.num i, .str l]
  | specPredAdm w p => wrap "SpeciesPredicateAdmissible" (print w ++ [.str p])
  | member d w s => wrap "Member" ([.str d] ++ print w ++ print s)
  | transAdm x y => wrap "TransportAdmissible" (print x ++ print y)
  | equivalent a x y => wrap "Equivalent" (print a ++ print x ++ print y)
  | compAuth a x y r o hx hy => wrap "CompressionAuthorized" (print a ++ print x ++ print y ++ [.str r, .str o, .str hx, .str hy])
  | eventAdm x e => wrap "EventAdmissible" (print x ++ [.str e])

def numTok : List Tok → Option (Nat × List Tok)
  | .num n :: rest => some (n, rest)
  | _ => none

def strTok : List Tok → Option (String × List Tok)
  | .str s :: rest => some (s, rest)
  | _ => none

def rpTok : List Tok → Option (List Tok)
  | .rp :: rest => some rest
  | _ => none

/-- Parse one expression with a bound on the nesting. -/
def parse : Nat → List Tok → Option (Expr × List Tok)
  | 0, _ => none
  | n + 1, .lp :: .sym s :: ts =>
    let one (k : Expr → Expr) : Option (Expr × List Tok) := do
      let (a, r) ← parse n ts; let r ← rpTok r; pure (k a, r)
    let two (k : Expr → Expr → Expr) : Option (Expr × List Tok) := do
      let (a, r) ← parse n ts; let (b, r) ← parse n r; let r ← rpTok r; pure (k a b, r)
    let three (k : Expr → Expr → Expr → Expr) : Option (Expr × List Tok) := do
      let (a, r) ← parse n ts; let (b, r) ← parse n r; let (c, r) ← parse n r; let r ← rpTok r; pure (k a b c, r)
    match s with
    | "Univ" => do let (i, r) ← numTok ts; let r ← rpTok r; pure (univ i, r)
    | "World" => do let (i, r) ← numTok ts; let r ← rpTok r; pure (worldS i, r)
    | "Species" => one speciesS
    | "Manif" => two manifS
    | "Trans" => two transS
    | "Hist" => one histS
    | "Witness" => one witnessS
    | "Id" => three idS
    | "CompEq" => do
      let (a, r) ← parse n ts; let (k, r) ← strTok r; let (x, r) ← parse n r; let (y, r) ← parse n r
      let r ← rpTok r; pure (compEqS a k x y, r)
    | "var" => do let (x, r) ← strTok ts; let r ← rpTok r; pure (var x, r)
    | "world" => do let (i, r) ← numTok ts; let (l, r) ← strTok r; let r ← rpTok r; pure (world i l, r)
    | "species" => do let (w, r) ← parse n ts; let (p, r) ← strTok r; let r ← rpTok r; pure (species w p, r)
    | "manif" => do
      let (w, r) ← parse n ts; let (s', r) ← parse n r; let (d, r) ← strTok r; let (rr, r) ← strTok r
      let (h, r) ← strTok r; let r ← rpTok r; pure (manif w s' d rr h, r)
    | "transport" => do
      let (x, r) ← parse n ts; let (y, r) ← parse n r; let (rr, r) ← strTok r; let r ← rpTok r
      pure (transport x y rr, r)
    | "historyEmpty" => one histEmpty
    | "historyExtend" => do let (h, r) ← parse n ts; let (e, r) ← strTok r; let r ← rpTok r; pure (histExtend h e, r)
    | "witness" => do let (p, r) ← parse n ts; let (rr, r) ← strTok r; let r ← rpTok r; pure (witness p rr, r)
    | "refl" => two refl
    | "compression" => do
      let (a, r) ← parse n ts; let (k, r) ← strTok r; let (x, r) ← parse n r; let (y, r) ← parse n r
      let r ← rpTok r; pure (compression a k x y, r)
    | "LawBundleAdmissible" => do let (i, r) ← numTok ts; let (l, r) ← strTok r; let r ← rpTok r; pure (lawAdm i l, r)
    | "SpeciesPredicateAdmissible" => do
      let (w, r) ← parse n ts; let (p, r) ← strTok r; let r ← rpTok r; pure (specPredAdm w p, r)
    | "Member" => do
      let (d, r) ← strTok ts; let (w, r) ← parse n r; let (s', r) ← parse n r; let r ← rpTok r; pure (member d w s', r)
    | "TransportAdmissible" => two transAdm
    | "Equivalent" => three equivalent
    | "CompressionAuthorized" => do
      let (a, r) ← parse n ts; let (x, r) ← parse n r; let (y, r) ← parse n r; let (rr, r) ← strTok r
      let (o, r) ← strTok r; let (hx, r) ← strTok r; let (hy, r) ← strTok r; let r ← rpTok r
      pure (compAuth a x y rr o hx hy, r)
    | "EventAdmissible" => do let (x, r) ← parse n ts; let (e, r) ← strTok r; let r ← rpTok r; pure (eventAdm x e, r)
    | _ => none
  | _ + 1, _ => none

/-- The parser reads back what was printed, whatever follows. -/
theorem parse_print : ∀ (e : Expr) (n : Nat) (rest : List Tok), e.size ≤ n → parse n (print e ++ rest) = some (e, rest) := by
  intro e
  induction e with
  | univ a0 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      simp [print, wrap, parse, numTok, rpTok]
  | worldS a0 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      simp [print, wrap, parse, numTok, rpTok]
  | speciesS a0 ih0 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h0 : ∀ r, parse n (print a0 ++ r) = some (a0, r) := fun r => ih0 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, rpTok, h0]
  | manifS a0 a1 ih0 ih1 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h0 : ∀ r, parse n (print a0 ++ r) = some (a0, r) := fun r => ih0 n r (by simp only [Expr.size] at h; omega)
      have h1 : ∀ r, parse n (print a1 ++ r) = some (a1, r) := fun r => ih1 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, rpTok, h0, h1]
  | transS a0 a1 ih0 ih1 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h0 : ∀ r, parse n (print a0 ++ r) = some (a0, r) := fun r => ih0 n r (by simp only [Expr.size] at h; omega)
      have h1 : ∀ r, parse n (print a1 ++ r) = some (a1, r) := fun r => ih1 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, rpTok, h0, h1]
  | histS a0 ih0 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h0 : ∀ r, parse n (print a0 ++ r) = some (a0, r) := fun r => ih0 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, rpTok, h0]
  | witnessS a0 ih0 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h0 : ∀ r, parse n (print a0 ++ r) = some (a0, r) := fun r => ih0 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, rpTok, h0]
  | idS a0 a1 a2 ih0 ih1 ih2 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h0 : ∀ r, parse n (print a0 ++ r) = some (a0, r) := fun r => ih0 n r (by simp only [Expr.size] at h; omega)
      have h1 : ∀ r, parse n (print a1 ++ r) = some (a1, r) := fun r => ih1 n r (by simp only [Expr.size] at h; omega)
      have h2 : ∀ r, parse n (print a2 ++ r) = some (a2, r) := fun r => ih2 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, rpTok, h0, h1, h2]
  | compEqS a0 a1 a2 a3 ih0 ih2 ih3 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h0 : ∀ r, parse n (print a0 ++ r) = some (a0, r) := fun r => ih0 n r (by simp only [Expr.size] at h; omega)
      have h2 : ∀ r, parse n (print a2 ++ r) = some (a2, r) := fun r => ih2 n r (by simp only [Expr.size] at h; omega)
      have h3 : ∀ r, parse n (print a3 ++ r) = some (a3, r) := fun r => ih3 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, strTok, rpTok, h0, h2, h3]
  | var a0 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      simp [print, wrap, parse, strTok, rpTok]
  | world a0 a1 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      simp [print, wrap, parse, strTok, numTok, rpTok]
  | species a0 a1 ih0 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h0 : ∀ r, parse n (print a0 ++ r) = some (a0, r) := fun r => ih0 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, strTok, rpTok, h0]
  | manif a0 a1 a2 a3 a4 ih0 ih1 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h0 : ∀ r, parse n (print a0 ++ r) = some (a0, r) := fun r => ih0 n r (by simp only [Expr.size] at h; omega)
      have h1 : ∀ r, parse n (print a1 ++ r) = some (a1, r) := fun r => ih1 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, strTok, rpTok, h0, h1]
  | transport a0 a1 a2 ih0 ih1 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h0 : ∀ r, parse n (print a0 ++ r) = some (a0, r) := fun r => ih0 n r (by simp only [Expr.size] at h; omega)
      have h1 : ∀ r, parse n (print a1 ++ r) = some (a1, r) := fun r => ih1 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, strTok, rpTok, h0, h1]
  | histEmpty a0 ih0 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h0 : ∀ r, parse n (print a0 ++ r) = some (a0, r) := fun r => ih0 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, rpTok, h0]
  | histExtend a0 a1 ih0 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h0 : ∀ r, parse n (print a0 ++ r) = some (a0, r) := fun r => ih0 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, strTok, rpTok, h0]
  | witness a0 a1 ih0 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h0 : ∀ r, parse n (print a0 ++ r) = some (a0, r) := fun r => ih0 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, strTok, rpTok, h0]
  | refl a0 a1 ih0 ih1 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h0 : ∀ r, parse n (print a0 ++ r) = some (a0, r) := fun r => ih0 n r (by simp only [Expr.size] at h; omega)
      have h1 : ∀ r, parse n (print a1 ++ r) = some (a1, r) := fun r => ih1 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, rpTok, h0, h1]
  | compression a0 a1 a2 a3 ih0 ih2 ih3 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h0 : ∀ r, parse n (print a0 ++ r) = some (a0, r) := fun r => ih0 n r (by simp only [Expr.size] at h; omega)
      have h2 : ∀ r, parse n (print a2 ++ r) = some (a2, r) := fun r => ih2 n r (by simp only [Expr.size] at h; omega)
      have h3 : ∀ r, parse n (print a3 ++ r) = some (a3, r) := fun r => ih3 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, strTok, rpTok, h0, h2, h3]
  | lawAdm a0 a1 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      simp [print, wrap, parse, strTok, numTok, rpTok]
  | specPredAdm a0 a1 ih0 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h0 : ∀ r, parse n (print a0 ++ r) = some (a0, r) := fun r => ih0 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, strTok, rpTok, h0]
  | member a0 a1 a2 ih1 ih2 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h1 : ∀ r, parse n (print a1 ++ r) = some (a1, r) := fun r => ih1 n r (by simp only [Expr.size] at h; omega)
      have h2 : ∀ r, parse n (print a2 ++ r) = some (a2, r) := fun r => ih2 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, strTok, rpTok, h1, h2]
  | transAdm a0 a1 ih0 ih1 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h0 : ∀ r, parse n (print a0 ++ r) = some (a0, r) := fun r => ih0 n r (by simp only [Expr.size] at h; omega)
      have h1 : ∀ r, parse n (print a1 ++ r) = some (a1, r) := fun r => ih1 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, rpTok, h0, h1]
  | equivalent a0 a1 a2 ih0 ih1 ih2 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h0 : ∀ r, parse n (print a0 ++ r) = some (a0, r) := fun r => ih0 n r (by simp only [Expr.size] at h; omega)
      have h1 : ∀ r, parse n (print a1 ++ r) = some (a1, r) := fun r => ih1 n r (by simp only [Expr.size] at h; omega)
      have h2 : ∀ r, parse n (print a2 ++ r) = some (a2, r) := fun r => ih2 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, rpTok, h0, h1, h2]
  | compAuth a0 a1 a2 a3 a4 a5 a6 ih0 ih1 ih2 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h0 : ∀ r, parse n (print a0 ++ r) = some (a0, r) := fun r => ih0 n r (by simp only [Expr.size] at h; omega)
      have h1 : ∀ r, parse n (print a1 ++ r) = some (a1, r) := fun r => ih1 n r (by simp only [Expr.size] at h; omega)
      have h2 : ∀ r, parse n (print a2 ++ r) = some (a2, r) := fun r => ih2 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, strTok, rpTok, h0, h1, h2]
  | eventAdm a0 a1 ih0 =>
    intro n rest h
    cases n with
    | zero => simp [Expr.size] at h
    | succ n =>
      have h0 : ∀ r, parse n (print a0 ++ r) = some (a0, r) := fun r => ih0 n r (by simp only [Expr.size] at h; omega)
      simp [print, wrap, parse, strTok, rpTok, h0]

/-- K0-META-001: distinct expressions have distinct concrete forms. -/
@[gaimua_req "GM-FML-063"]
theorem print_injective (e₁ e₂ : Expr) (h : print e₁ = print e₂) : e₁ = e₂ := by
  have h1 := parse_print e₁ (max e₁.size e₂.size) [] (Nat.le_max_left _ _)
  have h2 := parse_print e₂ (max e₁.size e₂.size) [] (Nat.le_max_right _ _)
  rw [h] at h1
  rw [h1] at h2
  cases h2; rfl

/-- K0-META-001: a token sequence is the concrete form of at most one expression. -/
@[gaimua_req "GM-FML-063"]
theorem parse_unique (ts : List Tok) (e₁ e₂ : Expr) (h₁ : print e₁ = ts) (h₂ : print e₂ = ts) : e₁ = e₂ :=
  print_injective e₁ e₂ (h₁.trans h₂.symm)

end GaiMua.K0
