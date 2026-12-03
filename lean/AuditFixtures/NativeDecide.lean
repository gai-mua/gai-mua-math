/-! Expected: an axiom outside the whitelist (the compiler-trust axiom of `native_decide`). -/
namespace AuditFixtures
theorem uses_native_decide : 2 ^ 20 = 1048576 := by native_decide
end AuditFixtures
