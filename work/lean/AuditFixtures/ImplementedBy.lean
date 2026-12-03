/-! Expected: IMPLEMENTED-BY. -/
namespace AuditFixtures
def fastImpl (n : Nat) : Nat := n + 1
@[implemented_by fastImpl] def slowSpec (n : Nat) : Nat := n + 1
end AuditFixtures
