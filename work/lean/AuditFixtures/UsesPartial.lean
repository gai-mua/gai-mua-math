/-! Expected: USES-PARTIAL (a `while` loop compiles through the partial `Lean.Loop.forIn.loop`). -/
namespace AuditFixtures
def countDown (n : Nat) : Nat := Id.run do
  let mut k := n
  while k > 0 do
    k := k - 1
  return k
end AuditFixtures
