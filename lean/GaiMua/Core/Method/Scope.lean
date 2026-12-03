module

public import GaiMua.Core.Method.Library

/-!
# The retrieval scope of premise selection (E10; `[GM-MCL-022]`)

Premise selection and library retrieval run within a scope configured per skeleton and world: namespace prefixes
that may be searched, and names that may not — the auxiliary layers of a development, its statement-only shells, its
own scaffolding. The search of ring R2 keeps only the premises in scope (`restrict`), and every retained premise is in
scope (`restrict_in_scope`); a premise outside the scope is reported as excluded, never used silently.
-/

@[expose] public section

namespace GaiMua.Method

structure Scope where
  skeleton : String
  world : String
  allow : List String
  block : List String
  deriving Repr

def Scope.admits (s : Scope) (name : String) : Bool :=
  s.allow.any (fun p => p.isPrefixOf name) && !s.block.any (fun b => b.isPrefixOf name)

def restrict (s : Scope) (premises : List String) : List String × List String :=
  (premises.filter s.admits, premises.filter (!s.admits ·))

/-- **Every retained premise is in scope, and every premise is either retained or reported** (`[GM-MCL-022]`). -/
@[gaimua_req "GM-MCL-022"]
theorem restrict_in_scope (s : Scope) (ps : List String) :
    (∀ p ∈ (restrict s ps).1, s.admits p = true) ∧ (∀ p ∈ ps, p ∈ (restrict s ps).1 ∨ p ∈ (restrict s ps).2) := by
  refine ⟨fun p hp => (List.mem_filter.1 hp).2, fun p hp => ?_⟩
  by_cases h : s.admits p = true
  · exact Or.inl (List.mem_filter.2 ⟨hp, h⟩)
  · exact Or.inr (List.mem_filter.2 ⟨hp, by simpa using h⟩)

/-- The scopes of M2.6: the method library and Mathlib for the toy worlds, without the auxiliary declarations of the
library (`_private`, the instances of the tests, the drafts). -/
def scopes : List Scope := [
  ⟨Library.positivity.id, "real-finite-sums", ["GaiMua.Method.", "Finset.", "mul_", "add_", "sq_", "pow_"],
    ["GaiMua.Method.Instances.", "_private"]⟩,
  ⟨Library.auxFunction.id, "finite-field-plane-F3", ["GaiMua.Method.", "Matrix.", "LinearMap."],
    ["GaiMua.Method.Instances.", "_private"]⟩]

def scopeOf (sk world : String) : Option Scope := scopes.find? fun s => s.skeleton == sk && s.world == world

end GaiMua.Method
