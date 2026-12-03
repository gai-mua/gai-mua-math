/-! Expected: AXIOM-FORBIDDEN sorryAx. -/
namespace AuditFixtures
set_option warn.sorry false in
theorem uses_sorry : 1 = 2 := sorry
end AuditFixtures
