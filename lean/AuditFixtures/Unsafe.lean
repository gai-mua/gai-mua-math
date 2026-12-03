/-! Expected: UNSAFE. -/
namespace AuditFixtures
unsafe def peek (n : Nat) : Nat := (unsafeCast n : Nat)
end AuditFixtures
