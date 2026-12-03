/-! Expected: EXTERN. -/
namespace AuditFixtures
@[extern "gaimua_fixture_add"] def externAdd (a b : Nat) : Nat := a + b
end AuditFixtures
