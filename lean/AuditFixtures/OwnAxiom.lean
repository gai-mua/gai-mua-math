/-! Expected: AXIOM-NOT-ADMITTED for an axiom declared by the module itself. -/
namespace AuditFixtures
axiom convenient : ∀ n : Nat, n + 1 = n + 1
theorem uses_own_axiom : (3 : Nat) + 1 = 3 + 1 := convenient 3
end AuditFixtures
