/-! Negative control of the negative controls: a theorem using only admitted axioms must not be flagged. -/
namespace AuditFixtures
theorem clean (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩
theorem clean_propext (p : Prop) : (p ∧ True) = p := propext ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
end AuditFixtures
