module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import GaiMua.Core.Method.Families.Positivity
public import GaiMua.Core.Method.Literature

/-!
# A conditional conclusion through the literature interface (E10)

Weil's bound for the elliptic curve `E : y² = x³ + x` over `𝔽₅`, by the positivity skeleton: the measured quantity is
`q + 1 − #E(𝔽₅)`, with the number of points computed by the kernel; the positive form is the Castelnuovo–Severi
inequality, entering as the literature input `CastelnuovoSeveri`. The conclusion `weil_F5` is a theorem of the form
`Lit "CastelnuovoSeveri" P → Q`: proved, and conditional on exactly that input, which the dependency closure
reports. (Here the form `5 r² + 2 r s + s²` is in fact nonnegative, and `weil_F5_unconditional` proves it; the
conditional theorem shows the interface, not a gap in the mathematics.)
-/

@[expose] public section

namespace GaiMua.Method.Conditional

/-- The points of `y² = x³ + x` over `𝔽₅`, with the point at infinity. -/
def pointCount : ℕ := ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter fun p => p.2 ^ 2 = p.1 ^ 3 + p.1).card + 1

theorem pointCount_eq : pointCount = 4 := by decide

/-- The instance of the positivity skeleton: genus `1`, `q = 5`, measured quantity `q + 1 − N`. -/
def weilInst : Positivity.Inst ℤ := ⟨1 * 5, 5 + 1 - (pointCount : ℤ), 1, 5 + 1 - (pointCount : ℤ)⟩

/-- **Weil's bound over `𝔽₅`, conditional on Castelnuovo–Severi.** -/
@[gaimua_req "GM-MCL-020"]
theorem weil_F5 (h : Lit "CastelnuovoSeveri" (Positivity.c0 weilInst)) :
    (5 + 1 - (pointCount : ℤ)) ^ 2 ≤ 4 * (1 * 5) * 1 :=
  Positivity.sound weilInst (certified2.2 ⟨h.holds, rfl⟩)

/-- The same bound without the literature input: for this curve the form is nonnegative by computation. -/
theorem weil_F5_unconditional : (5 + 1 - (pointCount : ℤ)) ^ 2 ≤ 4 * (1 * 5) * 1 := by
  rw [pointCount_eq]; norm_num

end GaiMua.Method.Conditional
