module

public import GaiMua.Core.Method.Skeleton

/-!
# The skeleton library: the declarations of the families (E1; eight in M2.6–M3, five more in M4.5)

Each family is declared here as data — roles, constraints, conclusion, the name of its soundness metatheorem and its
historical instances — so that the kernel service, which links no Mathlib, can report role gaps and check
registries against it. The mathematics of each family (the `Skeleton` value and its `sound` field) is in
`GaiMua.Core.Method.Families.*`; a family whose `soundTheorem` is `none` is stated but not yet proved, and no
instance of it is accepted (`[GM-MCL-001]`).

The historical instances are the generality requirement of `[GM-MCL-003]`: three works from three different fields
in which every role of the family had a stand-in. Their bibliographic records are in
`work/spec/extension/bibliography.yaml`, keyed as in `source`.
-/

@[expose] public section

namespace GaiMua.Method.Library

open CertKind

def pc : List CertKind := [.proof, .certificate]
def pcl : List CertKind := [.proof, .certificate, .literature]

/-! ## The four proved families -/

def auxFunction : SkeletonDecl where
  id := "aux-function.linear"
  family := "AuxFunction"
  roles := [
    ⟨"auxiliary", "a finite-dimensional space V of candidate auxiliary objects of bounded size",
      "V is finite-dimensional of dimension N", pc⟩,
    ⟨"vanishing", "a linear condition map ev : V → W, one coordinate of W per condition (multiplicities counted)",
      "W is finite-dimensional of dimension c", pc⟩,
    ⟨"size-bound", "the principle that a nonzero object of bounded size cannot satisfy every condition",
      "ev v = 0 implies v = 0", pcl⟩]
  constraints := ["ev is linear over the field of the world"]
  conclusion := "N ≤ c; and in the existence mode (Siegel), if c < N some nonzero object satisfies every condition"
  soundTheorem := some "GaiMua.Method.AuxFunction.sound"
  history := [
    ⟨"Stepanov's method for hyperelliptic curves", "number theory", "[Ext:Stepanov1969]; [Ext:Bombieri1974]",
      [("auxiliary", "polynomials in x and y of bounded degree"), ("vanishing", "vanishing to order m at every rational point"),
       ("size-bound", "a nonzero function of degree D has at most D zeros counted with multiplicity")]⟩,
    ⟨"Dvir's bound for Kakeya sets over finite fields", "combinatorics", "[Ext:Dvir2009]",
      [("auxiliary", "polynomials in n variables of degree at most q − 1"), ("vanishing", "vanishing at every point of the set"),
       ("size-bound", "restriction to the lines of a Kakeya set forces the polynomial to be zero")]⟩,
    ⟨"Thue's auxiliary polynomial in Diophantine approximation", "Diophantine approximation", "[Ext:Thue1909]",
      [("auxiliary", "polynomials in two variables with integer coefficients of bounded height"),
       ("vanishing", "vanishing to high order at the pair of the algebraic number"),
       ("size-bound", "a nonzero integer has absolute value at least one")]⟩]

def amplify : SkeletonDecl where
  id := "amplify.tensor-power"
  family := "Amplify"
  roles := [
    ⟨"multiplicative-quantity", "a nonnegative quantity a and its values amp n on the n-th power of the amplifier",
      "amp n = a^n for every n, and 0 ≤ a", pc⟩,
    ⟨"multiplicative-comparison", "a nonnegative comparison b and its values cmp n on the n-th power",
      "cmp n = b^n for every n, and 0 ≤ b", pc⟩,
    ⟨"single-bound", "one bound, valid at every power with one constant C",
      "amp n ≤ C · cmp n for every n ≥ 1, with C independent of n", pcl⟩]
  constraints := ["the constant C does not depend on the power n"]
  conclusion := "a ≤ b: the constant is removed in the limit"
  soundTheorem := some "GaiMua.Method.Amplify.sound"
  history := [
    ⟨"Deligne's proof of the Weil conjectures", "arithmetic geometry", "[Ext:Deligne1974]",
      [("multiplicative-quantity", "the absolute value of a Frobenius eigenvalue on a tensor power"),
       ("multiplicative-comparison", "the power of q of the weight"), ("single-bound", "the estimate from the Rankin square and rationality")]⟩,
    ⟨"The tensor power trick in harmonic analysis", "harmonic analysis", "[Ext:Tao2008]",
      [("multiplicative-quantity", "a norm of the tensor power of a function"), ("multiplicative-comparison", "the product of the norms"),
       ("single-bound", "an inequality with a dimension-free constant")]⟩,
    ⟨"Shannon's zero-error capacity", "information theory", "[Ext:Shannon1956]",
      [("multiplicative-quantity", "the independence number of a strong power of the confusability graph"),
       ("multiplicative-comparison", "the power of a single-letter bound"), ("single-bound", "a bound for one use of the channel")]⟩]

def positivity : SkeletonDecl where
  id := "positivity.binary-form"
  family := "Positivity"
  roles := [
    ⟨"positive-form", "a quadratic form α r² + β r s + γ s² on the span of two classes",
      "the form is nonnegative at every point of the span", pcl⟩,
    ⟨"measured-quantity", "the quantity to be bounded", "it equals the cross coefficient β", pcl⟩]
  constraints := ["the span is that of two classes of the world; its coefficients lie in an ordered ring"]
  conclusion := "measured² ≤ 4 α γ (the forcing inequality)"
  soundTheorem := some "GaiMua.Method.Positivity.sound"
  history := [
    ⟨"Weil's proof of the Riemann hypothesis for curves", "arithmetic geometry", "[Ext:Weil1948]",
      [("positive-form", "Castelnuovo–Severi on the span of the diagonal and the graph of Frobenius"),
       ("measured-quantity", "q + 1 − N, the trace of Frobenius")]⟩,
    ⟨"The Cauchy–Schwarz inequality", "analysis", "[Ext:Steele2004]",
      [("positive-form", "the square of the norm of r f + s g"), ("measured-quantity", "twice the inner product of f and g")]⟩,
    ⟨"Delsarte's linear programming bound", "coding theory", "[Ext:Delsarte1972]",
      [("positive-form", "the nonnegativity of the Krawtchouk transform of the distance distribution"),
       ("measured-quantity", "the size of the code")]⟩]

def bootstrapContinuity : SkeletonDecl where
  id := "bootstrap.continuity"
  family := "Bootstrap"
  roles := [
    ⟨"continuity", "a quantity f(t) along a deformation parameter t ∈ [0, 1]", "f is continuous on [0, 1]", pcl⟩,
    ⟨"start", "the quantity at the start of the deformation", "f(0) ≤ K′", pc⟩,
    ⟨"improvement", "an improvement of the bootstrap hypothesis", "K′ < K, and f(t) ≤ K implies f(t) ≤ K′ on [0, 1]", pcl⟩]
  constraints := ["the improved level K′ is strictly below the hypothesis level K"]
  conclusion := "f(t) ≤ K′ for every t ∈ [0, 1]"
  soundTheorem := some "GaiMua.Method.Bootstrap.continuity_sound"
  history := [
    ⟨"The bootstrap principle for nonlinear dispersive equations", "partial differential equations", "[Ext:Tao2006]",
      [("continuity", "the norm of the solution in time"), ("start", "the small initial data"),
       ("improvement", "the a priori estimate under the bootstrap hypothesis")]⟩,
    ⟨"The identity theorem for holomorphic functions", "complex analysis", "[Ext:Ahlfors1979]",
      [("continuity", "the derivatives of the difference along a path in a connected domain"),
       ("start", "a point where every derivative vanishes"),
       ("improvement", "vanishing of every derivative at a point gives it on a disc (the set is open and closed)")]⟩,
    ⟨"Connectedness arguments for the interval", "topology", "[Ext:Munkres2000]",
      [("continuity", "a continuous function on a connected space"), ("start", "a point where the property holds"),
       ("improvement", "the set where it holds is open and closed")]⟩]

def bootstrapDiscrete : SkeletonDecl where
  id := "bootstrap.discrete"
  family := "Bootstrap"
  roles := [
    ⟨"monotone", "an improvement map T", "T is monotone", pc⟩,
    ⟨"start", "a starting value x₀", "x₀ ≤ T x₀", pc⟩,
    ⟨"ceiling", "a level U that the map preserves", "x₀ ≤ U, and x ≤ U implies T x ≤ U", pcl⟩,
    ⟨"continuity", "the regularity of T", "T is continuous", pcl⟩]
  constraints := []
  conclusion := "the iterates of T from x₀ converge to a fixed point L of T with x₀ ≤ L ≤ U"
  soundTheorem := some "GaiMua.Method.Bootstrap.discrete_sound"
  history := [
    ⟨"Tarski's fixed point theorem", "order theory and logic", "[Ext:Tarski1955]",
      [("monotone", "a monotone map of a complete lattice"), ("start", "the bottom element"),
       ("ceiling", "the top element"), ("continuity", "Scott continuity for the iteration")]⟩,
    ⟨"Picard iteration for ordinary differential equations", "ordinary differential equations", "[Ext:Picard1890]",
      [("monotone", "the integral operator on ordered approximations"), ("start", "the constant initial approximation"),
       ("ceiling", "the a priori bound on the time interval"), ("continuity", "the Lipschitz continuity of the field")]⟩,
    ⟨"Kleene's least fixed point of a recursive definition", "computability theory", "[Ext:Kleene1952]",
      [("monotone", "the functional of the recursion"), ("start", "the everywhere undefined function"),
       ("ceiling", "the domain of partial functions"), ("continuity", "continuity of the functional")]⟩]

/-! ## The four families stated in M2.6 and proved in M3 (`GaiMua.Core.Method.Families.Proved`) -/

def localGlobal : SkeletonDecl where
  id := "local-global.descent"
  family := "LocalGlobal"
  roles := [
    ⟨"cover", "a cover of the object", "the members cover", pcl⟩,
    ⟨"local-solutions", "a solution on every member", "each is a solution", pc⟩,
    ⟨"overlap-compatibility", "the restrictions to the overlaps", "they agree (or a descent datum satisfies the cocycle condition)", pc⟩,
    ⟨"gluing", "the gluing principle of the world", "compatible local solutions glue to a global one", pcl⟩]
  constraints := ["the cover is a covering family of the site of the world"]
  conclusion := "a global solution restricting to the local ones"
  soundTheorem := some "GaiMua.Method.LocalGlobal.sound"
  history := [
    ⟨"The Hasse–Minkowski theorem", "number theory", "[Ext:Serre1973]",
      [("cover", "the completions of ℚ"), ("local-solutions", "solutions over every ℚ_p and ℝ"),
       ("overlap-compatibility", "none needed"), ("gluing", "the theorem for quadratic forms")]⟩,
    ⟨"Faithfully flat descent", "algebraic geometry", "[Ext:SGA1]",
      [("cover", "a faithfully flat morphism"), ("local-solutions", "a module over the cover"),
       ("overlap-compatibility", "a descent datum"), ("gluing", "effectivity of descent")]⟩,
    ⟨"The Chinese remainder theorem", "algebra", "[Ext:Lang2002]",
      [("cover", "pairwise coprime ideals"), ("local-solutions", "residues modulo each ideal"),
       ("overlap-compatibility", "automatic for coprime ideals"), ("gluing", "the isomorphism to the product")]⟩]

def density : SkeletonDecl where
  id := "density.increment"
  family := "Density"
  roles := [
    ⟨"dichotomy", "a structure/randomness dichotomy", "either the object is pseudorandom or it has a structured piece", pcl⟩,
    ⟨"counting", "the pseudorandom case", "pseudorandomness gives the desired configuration", pcl⟩,
    ⟨"increment", "the structured case", "passing to the structured piece raises the density by a fixed amount", pcl⟩,
    ⟨"termination", "the bounded quantity", "the density is at most one", pc⟩]
  constraints := ["the increment depends only on the current density"]
  conclusion := "after boundedly many increments the configuration is found"
  soundTheorem := some "GaiMua.Method.Density.sound"
  history := [
    ⟨"Roth's theorem on arithmetic progressions", "additive combinatorics", "[Ext:Roth1953]",
      [("dichotomy", "a large Fourier coefficient or none"), ("counting", "the count of progressions by Fourier analysis"),
       ("increment", "density increment on a subprogression"), ("termination", "density at most one")]⟩,
    ⟨"Szemerédi's regularity lemma", "graph theory", "[Ext:Szemeredi1978]",
      [("dichotomy", "a regular or an irregular pair"), ("counting", "the counting lemma"),
       ("increment", "energy increment of the refinement"), ("termination", "energy at most one")]⟩,
    ⟨"Furstenberg's multiple recurrence", "ergodic theory", "[Ext:Furstenberg1977]",
      [("dichotomy", "compact or weakly mixing extension"), ("counting", "recurrence for each kind of extension"),
       ("increment", "passing up the tower of extensions"), ("termination", "transfinite induction on the tower")]⟩]

def pigeonhole : SkeletonDecl where
  id := "pigeonhole.siegel"
  family := "Pigeonhole"
  roles := [
    ⟨"unknowns", "the number of unknowns", "N unknowns with values in a box", pc⟩,
    ⟨"equations", "the number of equations", "M equations with M < N, of bounded coefficients", pc⟩,
    ⟨"height-bound", "the size of the boxes", "more boxes in the source than the image can separate", pcl⟩]
  constraints := ["M < N"]
  conclusion := "a nonzero solution of bounded height"
  soundTheorem := some "GaiMua.Method.Pigeonhole.sound"
  history := [
    ⟨"Dirichlet's approximation theorem", "Diophantine approximation", "[Ext:Dirichlet1842]",
      [("unknowns", "the fractional parts of multiples"), ("equations", "one inequality"), ("height-bound", "the number of boxes")]⟩,
    ⟨"Siegel's lemma", "transcendence theory", "[Ext:Siegel1929]",
      [("unknowns", "the integer coefficients"), ("equations", "the linear equations"), ("height-bound", "the box of integer vectors")]⟩,
    ⟨"The Erdős–Szekeres theorem", "combinatorics", "[Ext:ErdosSzekeres1935]",
      [("unknowns", "the terms of the sequence"), ("equations", "the pairs of monotone lengths"), ("height-bound", "the grid of labels")]⟩]

def compactness : SkeletonDecl where
  id := "compactness.transfer"
  family := "Compactness"
  roles := [
    ⟨"finite-levels", "the statement at every finite level", "each finite level holds", pc⟩,
    ⟨"limit", "a limit object (ultraproduct, inverse limit, compactification)", "the limit exists", pcl⟩,
    ⟨"transfer", "a transfer principle", "the property passes between the levels and the limit", pcl⟩]
  constraints := []
  conclusion := "the statement for the limit, or a uniform finite bound"
  soundTheorem := some "GaiMua.Method.Compactness.sound"
  history := [
    ⟨"The compactness theorem of first-order logic", "mathematical logic", "[Ext:Godel1930]",
      [("finite-levels", "finitely satisfiable subsets"), ("limit", "an ultraproduct of models"), ("transfer", "Łoś's theorem")]⟩,
    ⟨"The Furstenberg correspondence principle", "ergodic theory", "[Ext:Furstenberg1977]",
      [("finite-levels", "densities in finite intervals"), ("limit", "an invariant measure"), ("transfer", "the correspondence")]⟩,
    ⟨"The Ax–Kochen theorem", "number theory", "[Ext:AxKochen1965]",
      [("finite-levels", "the fields ℚ_p and 𝔽_p((t)) for each p"), ("limit", "a non-principal ultraproduct"),
       ("transfer", "elementary equivalence of the ultraproducts")]⟩]

/-! ## The five families of M4.5 (D51): the mechanisms of the sign-only proof and of the RH/GRH formalization -/

def effectiveModule : SkeletonDecl where
  id := "amplify.effective-module"
  family := "EffectiveModule"
  roles := [
    ⟨"effective-module", "for each k, a remainder R_{k,n} and an actual module K_k",
      "ε_k R_{k,n} = tr(V)ⁿ ᵏ + tr(K_k)ⁿ: the trace of V^{⊗k} ⊕ K_k, multiplicities positive", pcl⟩,
    ⟨"power-bound", "a bound on the remainder", "|R_{k,n}| ≤ C_k (q^{k a + c_k})ⁿ for n ≥ 1", pcl⟩,
    ⟨"sublinear-loss", "the loss exponent c_k", "q ≥ 1 and c_k / k → 0", pc⟩]
  constraints := ["the eigenvalues are a multiset (algebraic multiplicities); the bound holds for unboundedly many k"]
  conclusion := "every eigenvalue α of V satisfies |α| ≤ qᵃ"
  soundTheorem := some "GaiMua.Method.EffectiveModule.sound"
  history := [
    ⟨"Deligne's proof of the Weil conjectures (the tensor power and the rationality of the L-function)",
      "arithmetic geometry", "[Ext:Deligne1974]",
      [("effective-module", "the cohomology of the k-th power, by Künneth"), ("power-bound", "the point count of the power"),
       ("sublinear-loss", "a loss independent of k, removed by k-th roots")]⟩,
    ⟨"The tensor power trick", "harmonic analysis", "[Ext:Tao2008]",
      [("effective-module", "the k-fold tensor power of a nonnegative function"), ("power-bound", "the lossy estimate applied to the power"),
       ("sublinear-loss", "a constant loss, removed by k-th roots")]⟩,
    ⟨"Shannon's zero-error capacity", "information theory", "[Ext:Shannon1956]",
      [("effective-module", "the independence numbers of the strong powers of the confusability graph"),
       ("power-bound", "a bound on the independence number of each power"), ("sublinear-loss", "the k-th root as k grows")]⟩]

def involution : SkeletonDecl where
  id := "positivity.involution"
  family := "Involution"
  roles := [
    ⟨"positive-form", "a sesquilinear form b on the space", "b(v, v) is real and positive for every v ≠ 0", pcl⟩,
    ⟨"adjoint", "an operator F† beside F", "b(F x, y) = b(x, F† y) for all x, y", pcl⟩,
    ⟨"multiplier", "a real number c", "F† F = c · 1", pcl⟩]
  constraints := ["the form and the operators act on one complex vector space"]
  conclusion := "every eigenvalue μ of F satisfies |μ|² = c"
  soundTheorem := some "GaiMua.Method.Involution.sound"
  history := [
    ⟨"Weil's proof of the Riemann hypothesis for curves (the positivity of the Rosati involution)",
      "arithmetic geometry", "[Ext:Weil1948]",
      [("positive-form", "the trace form Tr(φ φ†) on endomorphisms of the Jacobian"), ("adjoint", "the Rosati involution"),
       ("multiplier", "π† π = q for the Frobenius π")]⟩,
    ⟨"The standard conjectures (the Hodge-type positivity on algebraic correspondences)", "algebraic geometry",
      "[Ext:Kleiman1994]",
      [("positive-form", "the form Tr(f ∘ ᵗf) on algebraic correspondences, positive under the Hodge-type conjecture"),
       ("adjoint", "the transpose of a correspondence"), ("multiplier", "ᵗF ∘ F = qⁱ on degree i")]⟩,
    ⟨"Unitary elements of a C*-algebra", "operator theory", "[Ext:Murphy1990]",
      [("positive-form", "the inner product of a Hilbert space"), ("adjoint", "the operator adjoint"),
       ("multiplier", "u* u = 1")]⟩]

def landau : SkeletonDecl where
  id := "positivity.landau"
  family := "Landau"
  roles := [
    ⟨"nonnegative-coefficients", "the coefficients a_n of a series", "a_n ≥ 0 for every n", pcl⟩,
    ⟨"one-sided-growth", "a real point r ≥ 0 of the series", "the partial sums Σ_{n<N} a_n rⁿ are bounded above", pcl⟩]
  constraints := ["the coefficients are real"]
  conclusion := "the series converges absolutely at every complex z with |z| ≤ r"
  soundTheorem := some "GaiMua.Method.Landau.sound"
  history := [
    ⟨"Landau's theorem on Dirichlet series with nonnegative coefficients", "analytic number theory", "[Ext:Landau1905]",
      [("nonnegative-coefficients", "the coefficients of the series"), ("one-sided-growth", "convergence on the real axis")]⟩,
    ⟨"The Vivanti–Pringsheim theorem on power series", "complex analysis", "[Ext:Titchmarsh1939]",
      [("nonnegative-coefficients", "the Taylor coefficients"), ("one-sided-growth", "boundedness on the positive radius")]⟩,
    ⟨"Pringsheim's theorem in singularity analysis", "combinatorics", "[Ext:FlajoletSedgewick2009]",
      [("nonnegative-coefficients", "the counting sequence of a combinatorial class"),
       ("one-sided-growth", "the generating function on the positive real axis")]⟩]

def chain : SkeletonDecl where
  id := "multiplicity.chain"
  family := "Chain"
  roles := [
    ⟨"chain", "m steps and the order of vanishing of each step at each point of T",
      "every step raises the order at every point of T by at least one", pcl⟩,
    ⟨"size", "the final object", "the total order of the final object over T is at most D", pcl⟩]
  constraints := ["orders are natural numbers; T is finite"]
  conclusion := "m · |T| ≤ D"
  soundTheorem := some "GaiMua.Method.Chain.sound"
  history := [
    ⟨"Stepanov's method (derivatives of the auxiliary polynomial)", "number theory", "[Ext:Stepanov1969]",
      [("chain", "the vanishing of the first ℓ derivatives at the points of T"), ("size", "the degree of the auxiliary polynomial")]⟩,
    ⟨"Thue's auxiliary polynomial (vanishing to high order at one point)", "Diophantine approximation", "[Ext:Thue1909]",
      [("chain", "the vanishing of the derivatives up to the index at the approximation"), ("size", "the height and degree bound")]⟩,
    ⟨"The method of multiplicities", "combinatorics", "[Ext:DvirKoppartySaraf2013]",
      [("chain", "the vanishing of the Hasse derivatives along the lines"), ("size", "the degree of the interpolating polynomial")]⟩]

def integrality : SkeletonDecl where
  id := "size.integrality"
  family := "Integrality"
  roles := [
    ⟨"integrality", "a number x", "x is an integer of the ring in question (here ℤ[i])", pcl⟩,
    ⟨"nonvanishing", "the same number", "x ≠ 0", pcl⟩]
  constraints := ["the ring is discrete in ℂ"]
  conclusion := "|x| ≥ 1"
  soundTheorem := some "GaiMua.Method.Integrality.sound"
  history := [
    ⟨"Thue's theorem (a nonzero integer has absolute value at least one)", "Diophantine approximation", "[Ext:Thue1909]",
      [("integrality", "the value of the auxiliary polynomial at a rational point, cleared of denominators"),
       ("nonvanishing", "the nonvanishing from the index")]⟩,
    ⟨"Siegel's lemma and transcendence", "transcendence theory", "[Ext:Siegel1929]",
      [("integrality", "an algebraic integer built from the auxiliary function"), ("nonvanishing", "a zero estimate")]⟩,
    ⟨"The slope inequality (Bost)", "arithmetic geometry", "[Ext:Bost1996]",
      [("integrality", "an integral section of a hermitian vector bundle"), ("nonvanishing", "the evaluation map being injective")]⟩]

/-! ## The three families of route M (M4.5-8, D52) -/

def domination : SkeletonDecl where
  id := "motivic.domination"
  family := "Domination"
  roles := [
    ⟨"composition", "operators Γ : H(X) → H(Y) and Γᵗ back", "Γᵗ u Γ is algebraic on X for every algebraic u on Y", pcl⟩,
    ⟨"invertibility", "the operator Γᵗ Γ on H(X)", "Γᵗ Γ is invertible", pcl⟩,
    ⟨"intertwining", "the dual Lefschetz operators", "Λ_Y Γ = Γ Λ_X", pcl⟩,
    ⟨"dominating-B", "the variety Y", "the Lefschetz standard conjecture B holds for Y", pcl⟩]
  constraints := ["H(X) is finite-dimensional; the algebraic operators form a subalgebra containing L"]
  conclusion := "B holds for X"
  soundTheorem := some "GaiMua.Method.Domination.sound"
  history := [
    ⟨"Kleiman's reductions of B (products, hyperplane sections, abelian varieties)", "algebraic geometry",
      "[Ext:Kleiman1994]",
      [("composition", "correspondences composed with the projections"), ("invertibility", "an invertible correspondence"),
       ("intertwining", "compatibility with the Lefschetz operators"), ("dominating-B", "B for the factors")]⟩,
    ⟨"A curve and its Jacobian", "arithmetic geometry", "[Ext:Weil1948]",
      [("composition", "the Abel–Jacobi correspondence and its transpose"),
       ("invertibility", "the isomorphism of H¹ of the curve with H¹ of the Jacobian"),
       ("intertwining", "compatibility with the polarization"), ("dominating-B", "B for the abelian variety")]⟩,
    ⟨"The inverse of an element of a finite-dimensional algebra is a polynomial in it", "algebra", "[Ext:Lang2002]",
      [("composition", "the subalgebra generated"), ("invertibility", "a unit of the ambient algebra"),
       ("intertwining", "the commutation relation"), ("dominating-B", "membership of the given element")]⟩]

def polarizationLift : SkeletonDecl where
  id := "polarization.lift"
  family := "Lift"
  roles := [
    ⟨"embedding", "a linear map Φ from the space of X to that of Y", "Φ is injective", pcl⟩,
    ⟨"scaling", "a constant c", "c > 0 and b_Y(Φ x, Φ x) = c · b_X(x, x)", pcl⟩,
    ⟨"positive-target", "the form b_Y", "b_Y is positive definite", pcl⟩]
  constraints := ["the forms are real"]
  conclusion := "b_X is positive definite"
  soundTheorem := some "GaiMua.Method.Lift.sound"
  history := [
    ⟨"Milne's polarization argument for the Hodge standard conjecture", "arithmetic geometry", "[Ext:Milne2002]",
      [("embedding", "reduction of CM motives"), ("scaling", "compatibility of the polarizations"),
       ("positive-target", "the Hodge–Riemann polarization in characteristic 0")]⟩,
    ⟨"Restriction of an inner product to a subspace", "analysis", "[Ext:Steele2004]",
      [("embedding", "the inclusion of the subspace"), ("scaling", "c = 1"), ("positive-target", "the inner product")]⟩,
    ⟨"Positive forms over ℚ and their sublattices", "number theory", "[Ext:Serre1973]",
      [("embedding", "a sublattice"), ("scaling", "the restriction"), ("positive-target", "a positive definite form")]⟩]

def window : SkeletonDecl where
  id := "local.window"
  family := "Window"
  roles := [
    ⟨"known-positive", "the known part w of a diagonal form", "every entry of w is positive", pcl⟩,
    ⟨"small-block", "the unknown block u", "u has rank at most 3", pc⟩,
    ⟨"mod-four", "the local data", "s₋(w ⊕ u) ≡ 0 (mod 4)", pcl⟩]
  constraints := ["the entries are nonzero integers"]
  conclusion := "the block u is positive"
  soundTheorem := some "GaiMua.Method.Window.sound"
  history := [
    ⟨"Ancona's rank-two blocks in the Hodge standard conjecture", "arithmetic geometry", "[Ext:Ancona2021]",
      [("known-positive", "the Lefschetz part"), ("small-block", "a motive of rank two"),
       ("mod-four", "the Hilbert symbols from p-adic Hodge theory")]⟩,
    ⟨"The invariants of quadratic forms over ℚ", "number theory", "[Ext:Serre1973]",
      [("known-positive", "a positive subform"), ("small-block", "its complement"),
       ("mod-four", "the discriminant and the Hasse invariants")]⟩,
    ⟨"The oddity formula for lattices", "discrete geometry", "[Ext:ConwaySloane1999]",
      [("known-positive", "a positive sublattice"), ("small-block", "the complement"),
       ("mod-four", "the p-excesses and the oddity")]⟩]

/-- The library: every declared skeleton. -/
def all : List SkeletonDecl :=
  [auxFunction, amplify, positivity, bootstrapContinuity, bootstrapDiscrete, localGlobal, density, pigeonhole, compactness,
    effectiveModule, involution, landau, chain, integrality, domination, polarizationLift, window]

/-- The proved part of the library. -/
def proved : List SkeletonDecl := all.filter (·.soundTheorem.isSome)

/-- Every declaration of the library is well formed: roles named once, a certificate kind per role, every role named
in every historical instance, and three fields of history (`[GM-MCL-003]`). -/
@[gaimua_req "GM-MCL-003"]
theorem all_wellFormed : ∀ d ∈ all, d.wellFormed = true := by decide

/-- The library's identifiers are distinct. -/
theorem ids_nodup : (all.map (·.id)).Nodup := by decide

/-- All sixteen families are proved: AuxFunction, Amplify, Positivity and Bootstrap (in two skeletons) in M2.6;
LocalGlobal, Density, Pigeonhole and Compactness in M3; EffectiveModule, Involution, Landau, Chain and Integrality in
M4.5 (D51); Domination, Lift and Window for route M in M4.5-8 (D52). -/
theorem proved_families : (proved.map (·.family)).eraseDups =
    ["AuxFunction", "Amplify", "Positivity", "Bootstrap", "LocalGlobal", "Density", "Pigeonhole", "Compactness",
      "EffectiveModule", "Involution", "Landau", "Chain", "Integrality", "Domination", "Lift", "Window"] := by
  decide

end GaiMua.Method.Library
