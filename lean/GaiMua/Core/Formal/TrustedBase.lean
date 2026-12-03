module

public import GaiMua.Req

/-!
# The trusted base (R0) and the axiom whitelist (Chapters 67 and 70, `[GM-FML-072]`)

The only trusted base of the engine is the locked Lean kernel together with the three axioms below. Every exported
theorem of `GaiMua` must depend on a subset of them. The constants in `forbiddenConstants` are the ones through
which compiled code or an unproved assumption would enter a kernel judgment: `Lean.ofReduceBool` and
`Lean.ofReduceNat` (introduced by `native_decide` and by reduction to the compiler), `Lean.trustCompiler`, and
`sorryAx` (introduced by `sorry` and by elaboration errors). The audit of `AxiomAudit.lean` reads both lists from
here, so the gate and the documentation cannot drift apart.
-/

@[expose] public section

namespace GaiMua.TrustedBase

/-- The admitted axioms: propositional extensionality, global choice and quotient soundness. -/
@[gaimua_req "GM-FML-072"]
def admittedAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]

/-- Constants that must not occur in the axiom closure of any declaration on the trusted path. -/
@[gaimua_req "GM-FML-072"]
def forbiddenConstants : List String :=
  ["sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler"]

/-- The modules on the trusted path: everything below these prefixes is audited as R1. (`GaiMua.Req`, the
attribute that binds declarations to requirements, is metaprogram code and holds no judgment.) -/
def trustedPrefixes : List String := ["GaiMua.Core", "GaiMua.Records"]

/-- The Lean toolchain and the Mathlib revision the trusted base is pinned to (DECISIONS D3). -/
def leanToolchain : String := "leanprover/lean4:v4.36.0-rc2"
def mathlibRev : String := "b7fb16a940e9d6383e4376cecea18bb818a2d2e3"

theorem admitted_forbidden_disjoint : ∀ a ∈ admittedAxioms, a ∉ forbiddenConstants := by decide

end GaiMua.TrustedBase
