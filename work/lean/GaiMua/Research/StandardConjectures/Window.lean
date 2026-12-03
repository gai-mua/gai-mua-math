import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.QuadraticForm.Radical

/-!
# The window, for an arbitrary quadratic space (M5-5)

`GaiMua.Base.ModFour.window_definite` states the window on diagonal integer forms. Here it is stated for any
nondegenerate quadratic form `Q` on a finite-dimensional space over an ordered field, with Mathlib's signature
(`sigNeg`):

* `sigNeg_le_codim` — if `Q` is positive semidefinite on a subspace `W`, then `sigNeg Q + dim W ≤ dim M` (Sylvester);
* `window_posDef` — **if `Q` is nondegenerate, positive definite on a subspace of codimension at most 3, and
  `4 ∣ sigNeg Q`, then `Q` is positive definite.**

For the Hodge-type conjecture this is the step from "positive on the known part, and the signature right modulo 4"
(Ancona–Marmora) to "positive": the known part need not be orthogonal to the rest, only of codimension at most 3 in
the primitive classes.
-/

namespace GaiMua.Research.StandardConjectures.Window

open QuadraticMap

variable {𝕜 M : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M] [Module 𝕜 M]
  [FiniteDimensional 𝕜 M]

/-- **A positive semidefinite subspace bounds the negative index.** -/
theorem sigNeg_le_codim (Q : QuadraticForm 𝕜 M) (W : Submodule 𝕜 M) (hW : ∀ x ∈ W, 0 ≤ Q x) :
    sigNeg Q + Module.finrank 𝕜 W ≤ Module.finrank 𝕜 M := by
  have := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -Q) (V := W) (fun x hx => by
    simpa using hW x hx)
  simpa using this

/-- **The window.** -/
theorem window_posDef (Q : QuadraticForm 𝕜 M) (hrad : Q.radical = ⊥) (W : Submodule 𝕜 M)
    (hW : ∀ x ∈ W, x ≠ 0 → 0 < Q x) (hcodim : Module.finrank 𝕜 M ≤ Module.finrank 𝕜 W + 3)
    (h4 : 4 ∣ sigNeg Q) : Q.PosDef := by
  have hle := sigNeg_le_codim Q W fun x hx => by
    by_cases h0 : x = 0
    · simp [h0]
    · exact (hW x hx h0).le
  have hneg : sigNeg Q = 0 := by omega
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  rw [hneg, hrad, finrank_bot, add_zero, add_zero] at hsum
  obtain ⟨V, hV, hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
  have htop : V = ⊤ := Submodule.eq_top_of_finrank_eq (hV.trans hsum)
  intro x hx
  have := hpos ⟨x, htop ▸ Submodule.mem_top⟩ (fun h => hx (congrArg Subtype.val h))
  simpa using this

end GaiMua.Research.StandardConjectures.Window
