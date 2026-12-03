/-! Expected: PARTIAL. -/
namespace AuditFixtures
partial def loopForever (n : Nat) : Nat := if n = 0 then 0 else loopForever (n + 1)
end AuditFixtures
