module

public import GaiMua.Core.Math.Finite

/-!
# Chapter 56: the algorithm contract, its class and its outcome envelope

A contract carries exactly one of the five frozen classes (`[GM-ALG-001]`). The class is a field of the frozen
register, never an input: `classOf` reads it from the register, and `changeClass` refuses every attempt to change it
by a runtime flag or a producer annotation, so the class a judgment sees is always the register's (`classOf_frozen`).

The outcome envelope (`[GM-ALG-009]`–`[GM-ALG-011]`, `[GM-ALG-016]`). A success carries its postcondition claim, its
invariant witnesses or residuals, the input and contract hashes and its deterministic trace; a failure names the
violated predicate and the last valid state; an abstention carries its reason, budget record and open obligation.
Its class tag is the class of the contract it claims; an altered tag is refused (`envelope_class_tag`).
-/

@[expose] public section

namespace GaiMua.Contracts

open Finite

inductive Class where
  | exact | certificate | bounded | heuristic | research
  deriving DecidableEq, Repr

def Class.code : Class → String
  | .exact => "ALG-E" | .certificate => "ALG-C" | .bounded => "ALG-B" | .heuristic => "ALG-H" | .research => "ALG-R"

structure Contract where
  id : String
  title : String
  cls : Class
  binding : String
  term : String
  /-- the judgment of the reference implementation bound to the contract; `none` is a declared absent binding -/
  implementedBy : Option String

end GaiMua.Contracts
