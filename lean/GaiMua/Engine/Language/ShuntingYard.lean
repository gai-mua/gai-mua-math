import GaiMua.Core.Language.Notation

/-!
# The second parser (ring R2): the shunting-yard algorithm

An independent parser for the operator tables of `GaiMua.Language.Notation`, written by a different algorithm from the
profile's reference parser (precedence climbing). Its output is a candidate tree and nothing more: ring R1 compares
the two trees (`Notation.checkParsers`) and quarantines the input when they differ.
-/

namespace GaiMua.Engine.ShuntingYard

open Language.Notation

/-- Pop operators of higher precedence (or equal, for left-associative ones) onto the output stack. -/
def reduce (out : List Tree) (o : String) : Option (List Tree) :=
  match out with
  | r :: l :: rest => some (.app o l r :: rest)
  | _ => none

def popWhile (t : Table) (p : Nat) (a : Assoc) : Nat → List Tree → List String → Option (List Tree × List String)
  | 0, out, ops => some (out, ops)
  | fuel + 1, out, o :: ops =>
    match opInfo t o with
    | some (p', _) =>
      -- two non-associative operators of one precedence in sequence are a syntax error
      if p' == p && a == .none_ then none
      else if p' > p || (p' == p && a != .right) then do
        let out' ← reduce out o
        popWhile t p a fuel out' ops
      else some (out, o :: ops)
    | none => some (out, o :: ops)
  | _, out, [] => some (out, [])

def popToParen : Nat → List Tree → List String → Option (List Tree × List String)
  | 0, _, _ => none
  | _, out, "(" :: ops => some (out, ops)
  | fuel + 1, out, o :: ops => do popToParen fuel (← reduce out o) ops
  | _, _, [] => none

def finish : Nat → List Tree → List String → Option Tree
  | 0, _, _ => none
  | _, [e], [] => some e
  | fuel + 1, out, o :: ops => if o == "(" then none else do finish fuel (← reduce out o) ops
  | _, _, _ => none

def run (t : Table) : Nat → List Tree → List String → List Token → Option Tree
  | 0, _, _, _ => none
  | fuel + 1, out, ops, tok :: rest =>
    match tok with
    | .ident s => run t fuel (.atom s :: out) ops rest
    | .lparen => run t fuel out ("(" :: ops) rest
    | .rparen => do
      let (out', ops') ← popToParen (ops.length + 1) out ops
      run t fuel out' ops' rest
    | .op o => do
      let (p, a) ← opInfo t o
      let (out', ops') ← popWhile t p a (ops.length + 1) out ops
      run t fuel out' (o :: ops') rest
  | _, out, ops, [] => finish (ops.length + 2) out ops

/-- Parse a token list with the shunting-yard algorithm. -/
def parse (t : Table) (ts : List Token) : Option Tree := run t (ts.length + 1) [] [] ts

namespace Example

open GaiMua.Language.Notation.Example

/-- On the fixture profile the second parser agrees with the reference parser. -/
example : parse table [.ident "a", .op "+", .ident "b", .op "*", .ident "c"] =
    Language.Notation.parse table [.ident "a", .op "+", .ident "b", .op "*", .ident "c"] ∧
    parse table [.ident "a", .op "^", .ident "b", .op "^", .ident "c"] = some (.app "^" a (.app "^" b c)) ∧
    parse table [.ident "a", .op "=", .ident "b", .op "=", .ident "c"] = none ∧
    parse table [.lparen, .ident "a", .op "+", .ident "b", .rparen, .op "*", .ident "c"] = some (.app "*" (.app "+" a b) c) := by
  decide

end Example

end GaiMua.Engine.ShuntingYard
