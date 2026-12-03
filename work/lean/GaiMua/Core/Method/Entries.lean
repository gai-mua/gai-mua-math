module

public import GaiMua.Core.Method.Toy
public import GaiMua.Core.Method.Catalogue

/-!
# The registry of M2.6: worlds, bindings and entries (E1, E8)

The data substitute search reads. Every certificate is a Lean term that the kernel elaborates and checks when an
instance is assembled (`method.check`); the terms name the lemmas of `GaiMua.Core.Method.Instances`, so the
registry itself imports no Mathlib and the kernel service can read it. `entries_ok` and `bindings_ok` are the
well-formedness of the whole registry against the library (`[GM-MCL-004]`).

The worlds include one transfer that the registry cannot complete, on purpose: the positivity skeleton of Weil's
proof has both roles filled for a curve over `𝔽₅` (the positive form by Castelnuovo–Severi, a literature input, E10)
and only its measured quantity over `ℚ`, so its plan over `ℚ` has a role gap — the missing positive form — which is
the trigger of a rising-sea event (`[GM-MCL-005]`). The measured quantity over `ℚ` is reached through a bridge, the
explicit formula (`GaiMua.Method.Catalogue.uses`).
-/

@[expose] public section

namespace GaiMua.Method.Entries

open CertKind

def I := "GaiMua.Method.Instances"

def worlds : List World := [
  ⟨"finite-field-plane-F3", .finiteField, "the affine plane over 𝔽₃ and polynomials of degree at most 2 on it"⟩,
  ⟨"real-finite-sums", .finiteModel, "finite sequences of real numbers"⟩,
  ⟨"real-finite-sums-next", .finiteModel,
    "finite sequences of real numbers, a second pair; its positive form is left to a later round (E9)"⟩,
  ⟨"real-matrices", .finiteModel, "real square matrices acting on finite-dimensional real vector spaces"⟩,
  ⟨"real-line", .target, "real functions of one real variable"⟩,
  ⟨"curve-over-F5", .finiteField, "the elliptic curve y² = x³ + x over 𝔽₅ and divisors on its square"⟩,
  ⟨"number-field-Q", .target, "the rational numbers, their Dirichlet L-functions and explicit formulas"⟩,
  -- M4.5 (round 4, D51) and route M (D52)
  ⟨"frobenius-module-weight-2", .finiteModel, "a multiset of Frobenius eigenvalues and the traces of its tensor powers"⟩,
  ⟨"polynomials-over-Q", .finiteModel, "polynomials over ℚ, their roots and multiplicities"⟩,
  ⟨"weil-structures-Q2", .finiteModel, "Weil structures on ℚ² (algebraic subalgebra, L and Λ)"⟩,
  ⟨"integer-diagonal-forms", .finiteModel, "diagonal quadratic forms with nonzero integer entries"⟩]

def R4 := "GaiMua.Method.Round4"

def bindings : List Binding := [
  ⟨"finite-field-plane-F3", Library.auxFunction.id,
    "GaiMua.Method.AuxFunction.skeleton (ZMod 3) (Fin 6 → ZMod 3) (Fin 7 → ZMod 3)", s!"{I}.dvirToy",
    "[Ext:Dvir2009]"⟩,
  ⟨"real-finite-sums", Library.positivity.id, "GaiMua.Method.Positivity.skeleton ℝ",
    s!"{I}.csInst ![1, 2, 3] ![4, 5, 6]", "[Ext:Steele2004]"⟩,
  ⟨"real-finite-sums-next", Library.positivity.id, "GaiMua.Method.Positivity.skeleton ℝ",
    s!"{I}.csInst ![1, 2, 3] ![4, 5, 7]", "[Ext:Steele2004]"⟩,
  ⟨"real-matrices", Library.amplify.id, "GaiMua.Method.Amplify.skeleton",
    s!"{I}.eigenInst {I}.swap ![1, -1] (-1) 0 1", "[Ext:Tao2008]"⟩,
  ⟨"real-line", Library.bootstrapDiscrete.id, "GaiMua.Method.Bootstrap.discrete", s!"{I}.radicalInst",
    "[Ext:Picard1890]"⟩,
  ⟨"real-line", Library.bootstrapContinuity.id, "GaiMua.Method.Bootstrap.continuity", s!"{I}.halfInst",
    "[Ext:Tao2006]"⟩,
  ⟨"frobenius-module-weight-2", Library.effectiveModule.id, "GaiMua.Method.EffectiveModule.skeleton", s!"{R4}.r10 5",
    "[Ext:Deligne1974]"⟩,
  ⟨"curve-over-F5", Library.involution.id, "GaiMua.Method.Involution.skeleton (Fin 2 → ℂ)", s!"{R4}.r11",
    "[Ext:Weil1948]"⟩,
  ⟨"polynomials-over-Q", Library.chain.id, "GaiMua.Method.Chain.skeleton", s!"{R4}.r14 {R4}.toy \{0, 1} 2",
    "[Ext:Stepanov1969]"⟩,
  ⟨"weil-structures-Q2", Library.domination.id, "GaiMua.Method.Domination.skeleton",
    "(⟨GaiMua.Method.Domination.Ytop, GaiMua.Method.Domination.Ytop, inferInstanceAs (FiniteDimensional ℚ (Fin 2 → ℚ)), GaiMua.Method.Domination.I2, GaiMua.Method.Domination.I2⟩ : GaiMua.Method.Domination.Inst)",
    "[Ext:Kleiman1994]"⟩,
  ⟨"real-line", Library.polarizationLift.id, "GaiMua.Method.Lift.skeleton",
    "(⟨fun x y => x * y, fun x y => x * y, LinearMap.id, 1⟩ : GaiMua.Method.Lift.Inst)", "[Ext:Milne2002]"⟩,
  ⟨"integer-diagonal-forms", Library.window.id, "GaiMua.Method.Window.skeleton",
    "(⟨[1], [2, 3, 5]⟩ : GaiMua.Method.Window.Inst)", "[Ext:Serre1973]"⟩]

def entries : List Entry := [
  -- AuxFunction in the plane over 𝔽₃ (Dvir, toy scale)
  ⟨"finite-field-plane-F3", Library.auxFunction.id, "auxiliary", "polynomials of degree ≤ 2 in two variables (6 monomials)",
    .proof, s!"{I}.dvirToy_aux", ["degree", "dimension"], "[Ext:Dvir2009]"⟩,
  ⟨"finite-field-plane-F3", Library.auxFunction.id, "vanishing", "evaluation at the 7 points of a Kakeya set",
    .proof, s!"{I}.dvirToy_cond", ["vanishing"], "[Ext:Dvir2009]"⟩,
  ⟨"finite-field-plane-F3", Library.auxFunction.id, "size-bound", "a left inverse of the evaluation over 𝔽₃",
    .certificate, s!"{I}.dvirToy_size", ["injectivity"], "[Ext:Dvir2009]"⟩,
  -- Positivity for finite real sums (Cauchy–Schwarz)
  ⟨"real-finite-sums", Library.positivity.id, "positive-form", "the form Σ (r fᵢ + s gᵢ)²", .proof,
    s!"{I}.cs_form_nonneg ![1, 2, 3] ![4, 5, 6]", ["nonnegativity"], "[Ext:Steele2004]"⟩,
  ⟨"real-finite-sums", Library.positivity.id, "measured-quantity", "twice the inner product of f and g", .proof,
    "rfl", ["identity"], "[Ext:Steele2004]"⟩,
  ⟨"real-finite-sums-next", Library.positivity.id, "measured-quantity", "twice the inner product of f and g", .proof,
    "rfl", ["identity"], "[Ext:Steele2004]"⟩,
  -- Amplify for a power-bounded matrix
  ⟨"real-matrices", Library.amplify.id, "multiplicative-quantity", "|λ|ᵏ, the modulus of the eigenvalue of Aᵏ",
    .proof, s!"{I}.eigenInst_c0 {I}.swap ![1, -1] (-1) 0 1", ["multiplicativity"], "[Ext:Tao2008]"⟩,
  ⟨"real-matrices", Library.amplify.id, "multiplicative-comparison", "the constant sequence 1", .proof,
    s!"{I}.eigenInst_c1 {I}.swap ![1, -1] (-1) 0 1", ["multiplicativity"], "[Ext:Tao2008]"⟩,
  ⟨"real-matrices", Library.amplify.id, "single-bound", "the bounded orbit of one coordinate of the eigenvector",
    .proof, s!"{I}.eigenInst_c2 {I}.swap ![1, -1] (-1) 0 1 {I}.swap_eigen (by norm_num) {I}.swap_orbit",
    ["uniform bound"], "[Ext:Tao2008]"⟩,
  -- Bootstrap on the real line
  ⟨"real-line", Library.bootstrapDiscrete.id, "monotone", "x ↦ √(2 + x)", .proof, s!"{I}.radical_mono",
    ["order"], "[Ext:Picard1890]"⟩,
  ⟨"real-line", Library.bootstrapDiscrete.id, "start", "x₀ = 0", .proof, s!"{I}.radical_start", ["order"],
    "[Ext:Picard1890]"⟩,
  ⟨"real-line", Library.bootstrapDiscrete.id, "ceiling", "the level 2", .proof, s!"{I}.radical_ceiling",
    ["order"], "[Ext:Picard1890]"⟩,
  ⟨"real-line", Library.bootstrapDiscrete.id, "continuity", "continuity of the square root", .proof,
    s!"{I}.radical_continuous", ["continuity"], "[Ext:Picard1890]"⟩,
  ⟨"real-line", Library.bootstrapContinuity.id, "continuity", "t ↦ t / 2 on [0, 1]", .proof, s!"{I}.half_k0",
    ["continuity"], "[Ext:Tao2006]"⟩,
  ⟨"real-line", Library.bootstrapContinuity.id, "start", "the value 0 at t = 0", .proof, s!"{I}.half_k1",
    ["order"], "[Ext:Tao2006]"⟩,
  ⟨"real-line", Library.bootstrapContinuity.id, "improvement", "t / 2 ≤ 2 implies t / 2 ≤ 1 on [0, 1]", .proof,
    s!"{I}.half_k2", ["order"], "[Ext:Tao2006]"⟩,
  -- Positivity for a curve over 𝔽₅ (Weil, through Castelnuovo–Severi) and over ℚ (no positive form registered)
  ⟨"curve-over-F5", Library.positivity.id, "positive-form",
    "Castelnuovo–Severi on the span of the diagonal and the graph of Frobenius", .literature, "CastelnuovoSeveri",
    ["nonnegativity"], "[Ext:Weil1948]"⟩,
  ⟨"curve-over-F5", Library.positivity.id, "measured-quantity", "q + 1 − N, the trace of Frobenius", .proof, "rfl",
    ["identity"], "[Ext:Weil1948]"⟩,
  -- round 4 (M4.5-6): the sign-only amplification, the Rosati involution on H¹, Stepanov's counting step
  ⟨"frobenius-module-weight-2", Library.effectiveModule.id, "effective-module",
    "V = {5} with remainder −5ⁿᵏ: the trace of V^⊗k up to the sign −1", .proof, s!"{R4}.r10_c0 5", ["trace"],
    "[Ext:Deligne1974]"⟩,
  ⟨"frobenius-module-weight-2", Library.effectiveModule.id, "power-bound", "|R(k, n)| ≤ (5^k)ⁿ", .proof,
    s!"{R4}.r10_c1 5 (by norm_num)", ["growth"], "[Ext:Deligne1974]"⟩,
  ⟨"frobenius-module-weight-2", Library.effectiveModule.id, "sublinear-loss", "no loss (c_k = 0)", .proof,
    s!"{R4}.r10_c2 5 (by norm_num)", ["growth"], "[Ext:Deligne1974]"⟩,
  ⟨"curve-over-F5", Library.involution.id, "positive-form", "the standard Hermitian form on H¹ ⊗ ℂ", .proof,
    s!"{R4}.r11_c0", ["positivity"], "[Ext:Weil1948]"⟩,
  ⟨"curve-over-F5", Library.involution.id, "adjoint", "the Rosati adjoint diag(1 − 2i, 1 + 2i) of Frobenius", .proof,
    s!"{R4}.r11_c1", ["adjunction"], "[Ext:Weil1948]"⟩,
  ⟨"curve-over-F5", Library.involution.id, "multiplier", "F† F = 5 = q", .proof, s!"{R4}.r11_c2", ["identity"],
    "[Ext:Weil1948]"⟩,
  ⟨"polynomials-over-Q", Library.chain.id, "chain", "the orders j ↦ j of the derivatives of X²(X − 1)² read from the top",
    .proof, s!"{R4}.r14_c0 {R4}.toy \{0, 1} 2", ["order"], "[Ext:Stepanov1969]"⟩,
  ⟨"polynomials-over-Q", Library.chain.id, "size", "a polynomial has at most deg roots with multiplicity", .proof,
    s!"{R4}.toy_c1", ["degree"], "[Ext:Stepanov1969]"⟩,
  -- route M (D52): the three skeletons on their nonempty instances
  ⟨"weil-structures-Q2", Library.domination.id, "composition", "every operator of ℚ² is algebraic", .proof,
    "(GaiMua.Method.certified4.1 GaiMua.Method.Domination.nonvacuous).1", ["algebraicity"], "[Ext:Kleiman1994]"⟩,
  ⟨"weil-structures-Q2", Library.domination.id, "invertibility", "Γᵗ Γ = 1", .proof,
    "(GaiMua.Method.certified4.1 GaiMua.Method.Domination.nonvacuous).2.1", ["invertibility"], "[Ext:Kleiman1994]"⟩,
  ⟨"weil-structures-Q2", Library.domination.id, "intertwining", "Γ = 1 commutes with Λ", .proof,
    "(GaiMua.Method.certified4.1 GaiMua.Method.Domination.nonvacuous).2.2.1", ["Lefschetz"], "[Ext:Kleiman1994]"⟩,
  ⟨"weil-structures-Q2", Library.domination.id, "dominating-B", "B on ℚ² with every operator algebraic", .proof,
    "(GaiMua.Method.certified4.1 GaiMua.Method.Domination.nonvacuous).2.2.2", ["algebraicity"], "[Ext:Kleiman1994]"⟩,
  ⟨"real-line", Library.polarizationLift.id, "embedding", "the identity of ℝ", .proof,
    "(GaiMua.Method.certified3.1 GaiMua.Method.Lift.nonvacuous).1", ["injectivity"], "[Ext:Milne2002]"⟩,
  ⟨"real-line", Library.polarizationLift.id, "scaling", "c = 1", .proof,
    "(GaiMua.Method.certified3.1 GaiMua.Method.Lift.nonvacuous).2.1", ["scaling"], "[Ext:Milne2002]"⟩,
  ⟨"real-line", Library.polarizationLift.id, "positive-target", "the square x · x", .proof,
    "(GaiMua.Method.certified3.1 GaiMua.Method.Lift.nonvacuous).2.2", ["positivity"], "[Ext:Milne2002]"⟩,
  ⟨"integer-diagonal-forms", Library.window.id, "known-positive", "w = ⟨1⟩", .proof,
    "(GaiMua.Method.certified3.1 GaiMua.Method.Window.nonvacuous).1", ["sign"], "[Ext:Serre1973]"⟩,
  ⟨"integer-diagonal-forms", Library.window.id, "small-block", "u = ⟨2, 3, 5⟩, rank 3", .proof,
    "(GaiMua.Method.certified3.1 GaiMua.Method.Window.nonvacuous).2.1", ["rank"], "[Ext:Serre1973]"⟩,
  ⟨"integer-diagonal-forms", Library.window.id, "mod-four", "s₋ = 0", .proof,
    "(GaiMua.Method.certified3.1 GaiMua.Method.Window.nonvacuous).2.2", ["Hasse invariant"], "[Ext:Serre1973]"⟩]

/-- The registry substitute search reads: the entries, and the entries derived from the uses of the bridges. -/
def registry : List Entry := entries ++ Catalogue.derived

/-- Every entry of the registry is well formed against the library (`[GM-MCL-004]`). -/
@[gaimua_req "GM-MCL-004"]
theorem entries_ok : entries.all (entryOk Library.all) = true := by decide +kernel

/-- Every binding names a proved skeleton of the library. -/
@[gaimua_req "GM-MCL-004"]
theorem bindings_ok : bindings.all (bindingOk Library.all) = true := by decide +kernel

/-- The positivity skeleton has no gap for the curve over `𝔽₅` and exactly one over `ℚ`: the positive form. -/
@[gaimua_req "GM-MCL-005"]
theorem weil_gap_over_Q :
    (gaps registry Library.positivity "curve-over-F5").isEmpty = true ∧
      (gaps registry Library.positivity "number-field-Q").map (·.role) = ["positive-form"] := by
  decide +kernel

end GaiMua.Method.Entries
