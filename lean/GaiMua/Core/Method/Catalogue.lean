module

public import GaiMua.Core.Method.CostModels
public import GaiMua.Core.Method.Registry

/-!
# The method catalogue: positivity converters, invariant bridges, tower and averaging templates (E4–E6)

Every entry names what it serves (a role of a skeleton, or a remedy of the exponent ledger) and its status: `proof`
— a theorem of this library, with the Lean statement it proves, which the kernel checks against the theorem
(`method.library`, tests) — or `literature` — an external theorem with its source, which enters an argument only
through the literature interface as a hypothesis (E10) and leaves every conclusion that uses it conditional.

A **use** of a bridge gives a role of a skeleton a stand-in in a world through the bridge; substitute search reads
the uses as entries (`derived`), so a chain of transfers is part of its search space (`[GM-MCL-014]`). A use of a
literature bridge yields a literature entry, which the kernel's `method.check` admits only through E10.

`catalogue_ok` is the well-formedness of the catalogue (`[GM-MCL-013]`–`[GM-MCL-015]`); `remedies_resolve`: every
remedy registered in the cost models of `GaiMua.Core.Method.CostModels` is realised by a template of the catalogue.
-/

@[expose] public section

namespace GaiMua.Method.Catalogue

structure Item where
  id : String
  capability : String
  description : String
  serves : String
  status : String
  theoremName : String
  statement : String
  source : String
  remedies : List String
  deriving Repr

def C := "GaiMua.Method.Converters"
def T := "GaiMua.Method.Transfer"
def W := "GaiMua.Method.Tower"

def converters : List Item := [
  ⟨"castelnuovo-forcing", "E4", "a binary form nonnegative on the integer points of a span forces the discriminant",
    "positivity.binary-form / forcing inequality", "proof", s!"{C}.castelnuovo_toy",
    "∀ g q N : ℤ, (∀ r s : ℤ, 0 ≤ g * q * r * r + (q + 1 - N) * r * s + g * s * s) → (q + 1 - N) ^ 2 ≤ 4 * g ^ 2 * q",
    "[Ext:Weil1948]; [Ext:Hartshorne1977]", []⟩,
  ⟨"gram", "E4", "the Gram form of two vectors is nonnegative: Cauchy–Schwarz", "positivity.binary-form / forcing inequality",
    "proof", s!"{C}.gram_inner",
    "∀ x y : EuclideanSpace ℝ (Fin 3), (inner ℝ x y) ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2", "[Ext:Steele2004]", []⟩,
  ⟨"cauchy-schwarz-sums", "E4", "Cauchy–Schwarz for finite sums", "positivity.binary-form / forcing inequality", "proof",
    "GaiMua.Method.Instances.cauchy_schwarz",
    "∀ f g : Fin 4 → ℝ, (∑ i, f i * g i) ^ 2 ≤ (∑ i, f i ^ 2) * ∑ i, g i ^ 2", "[Ext:Steele2004]", []⟩,
  ⟨"pringsheim-finite", "E4", "nonnegative coefficients: the modulus is largest on the positive axis (finite core)",
    "amplify / single bound", "proof", s!"{C}.nonneg_coeff_modulus",
    "∀ (a : ℕ → ℝ) (n : ℕ), (∀ k, 0 ≤ a k) → ∀ z : ℂ, ‖∑ k ∈ Finset.range n, (a k : ℂ) * z ^ k‖ ≤ ∑ k ∈ Finset.range n, a k * ‖z‖ ^ k",
    "[Ext:Titchmarsh1939]", []⟩,
  ⟨"pringsheim", "E4", "a power series with nonnegative coefficients is singular at the positive point of its circle of convergence",
    "positivity / singularity on the positive axis", "literature", "",
    "Pringsheim's theorem", "[Ext:Titchmarsh1939]", []⟩,
  ⟨"landau-finite", "E4", "a Dirichlet polynomial with nonnegative coefficients is largest on the real axis (finite Landau)",
    "positivity / zero-free region by sign", "proof", s!"{C}.dirichlet_poly_modulus",
    "∀ (a : ℕ → ℝ) (n : ℕ), (∀ k, 0 ≤ a k) → ∀ s : ℂ, ‖∑ k ∈ Finset.range n, (a (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ∑ k ∈ Finset.range n, a (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-s.re)",
    "[Ext:Landau1905]", []⟩,
  ⟨"landau", "E4", "a Dirichlet series with nonnegative coefficients is singular at the real point of its abscissa",
    "positivity / zero-free region by sign", "literature", "", "Landau's theorem", "[Ext:Landau1905]", []⟩,
  ⟨"rankin-selberg", "E4", "the Rankin–Selberg square of an L-function has nonnegative coefficients",
    "K4-M / positivity in the automorphic world", "literature", "", "the Rankin–Selberg method",
    "[Ext:Rankin1939]; [Ext:Selberg1940]", []⟩,
  ⟨"rallis-petersson", "E4", "the Petersson norm of a theta lift is a positive multiple of a special L-value",
    "K4-M / positivity in the automorphic world", "literature", "", "the Rallis inner product formula", "[Ext:Rallis1987]", []⟩,
  ⟨"weil-explicit-positivity", "E4", "the Riemann hypothesis is equivalent to the positivity of Weil's distribution",
    "K4 / positivity of the explicit formula", "literature", "", "Weil's positivity criterion", "[Ext:Weil1952]", []⟩]

def bridges : List Item := [
  ⟨"parseval-for-cancellation", "E5", "the cancellation of a Gauss-type sum replaced by an identity of squares of transforms",
    "measured quantity: a sum with phases → its ℓ² size", "proof", s!"{T}.parseval",
    "∀ Φ : ZMod 7 → ℂ, ∑ k, ‖ZMod.dft Φ k‖ ^ 2 = ((7 : ℕ) : ℝ) * ∑ j, ‖Φ j‖ ^ 2", "[Ext:Katz1988]", []⟩,
  ⟨"parseval-dilated", "E5", "Parseval after a change of variable by a unit (the step of the iterated Parseval of K4-S)",
    "measured quantity: a sum with phases → its ℓ² size", "proof", s!"{T}.parseval_dilate",
    "∀ (Φ : ZMod 7 → ℂ) (u : (ZMod 7)ˣ), ∑ y, ‖ZMod.dft Φ (u * y)‖ ^ 2 = ((7 : ℕ) : ℝ) * ∑ j, ‖Φ j‖ ^ 2",
    "[Ext:Katz1988]", []⟩,
  ⟨"landau-zero-free", "E5", "no zeros to the right of θ from a one-sided bound of a nonnegative combination",
    "measured quantity: zeros → one-sided growth", "literature", "", "Landau's theorem, zero-free form", "[Ext:Landau1905]", []⟩,
  ⟨"explicit-formula", "E5", "zeros of an L-function ↔ sums over primes weighted by a test function",
    "measured quantity: zeros → prime sums", "literature", "", "the explicit formula", "[Ext:Weil1952]", []⟩,
  ⟨"point-count-zeros", "E5", "point counts of a curve over the extensions of 𝔽_q ↔ the zeros of its zeta function",
    "measured quantity: point counts → Frobenius eigenvalues", "literature", "", "rationality of the zeta function of a curve",
    "[Ext:Weil1948]", []⟩]

def templates : List Item := [
  ⟨"amplifier-longer-chain", "E6", "more applications of the amplifier: a longer chain of lifts, a higher tensor power",
    "remedy", "proof", "GaiMua.Method.Amplify.sound",
    "∀ i : GaiMua.Method.Amplify.Inst, GaiMua.Method.Amplify.skeleton.Certified i → i.a ≤ i.b", "[Ext:Tao2008]",
    ["lengthen the chain of lifts"]⟩,
  ⟨"tower-limit", "E6", "a bound uniform along a tower passes to the limit", "remedy", "proof", s!"{W}.tower_limit_bound",
    "∀ (a : ℕ → ℝ) (L B : ℝ), (∀ n, a n ≤ B) → Filter.Tendsto a Filter.atTop (nhds L) → L ≤ B", "[Ext:Weil1948]", []⟩,
  ⟨"smooth-degree", "E6", "a degree d with d + 1 divisible by every prime up to Y exists", "remedy", "proof",
    s!"{W}.exists_smooth", "∀ Y : ℕ, ∃ d, ∀ p ≤ Y, Nat.Prime p → p ∣ d + 1", "[Ext:Iwasawa1959]", []⟩,
  ⟨"averaging-family", "E6", "a lower bound for the average over a family gives a good member", "remedy", "proof",
    s!"{W}.exists_ge_average",
    "∀ (s : Finset ℕ), s.Nonempty → ∀ (g : ℕ → ℝ) (c : ℝ), (s.card : ℝ) * c ≤ ∑ i ∈ s, g i → ∃ i ∈ s, c ≤ g i",
    "[Ext:IwaniecKowalski2004]", ["average over a family of Hecke characters (E6)"]⟩,
  ⟨"seesaw", "E6", "the two sums of a finite double sum exchange", "remedy", "proof", s!"{W}.seesaw",
    "∀ (s t : Finset ℕ) (f : ℕ → ℕ → ℤ), ∑ i ∈ s, ∑ j ∈ t, f i j = ∑ j ∈ t, ∑ i ∈ s, f i j", "[Ext:Kudla1984]", []⟩]

def all : List Item := converters ++ bridges ++ templates

def Item.ok (e : Item) : Bool :=
  !e.id.isEmpty && !e.description.isEmpty && !e.serves.isEmpty && !e.source.isEmpty &&
    (e.status == "literature" && e.theoremName.isEmpty ||
      e.status == "proof" && !e.theoremName.isEmpty && !e.statement.isEmpty)

/-- **The catalogue is well formed**: identifiers unique; a proof entry names its theorem and its statement; a
literature entry names no theorem and carries its source. -/
@[gaimua_req "GM-MCL-013" "GM-MCL-014" "GM-MCL-015"]
theorem catalogue_ok : all.all Item.ok = true ∧ (all.map (·.id)).Nodup := by decide +kernel

/-- The remedies the cost models register. -/
def ledgerRemedies : List String :=
  (CostModels.chainNaive.rows ++ CostModels.chainAveraged.rows ++ CostModels.hyperbola.rows).map (·.remedy)
    |>.filter (· != "none")

/-- **Every remedy of the ledger is realised by a template.** -/
@[gaimua_req "GM-MCL-015"]
theorem remedies_resolve : ledgerRemedies.all (fun r => templates.any (·.remedies.contains r)) = true := by
  decide +kernel

/-! ## Uses of the bridges in substitute search -/

structure Use where
  bridge : String
  world : String
  skeleton : String
  role : String
  standIn : String
  profile : List String
  deriving Repr

def uses : List Use := [
  ⟨"explicit-formula", "number-field-Q", Library.positivity.id, "measured-quantity",
    "the sum over primes of the explicit formula", ["identity"]⟩]

/-- The entries substitute search derives from the uses of the bridges. -/
def derived : List Entry := uses.filterMap fun u =>
  match bridges.find? (·.id == u.bridge) with
  | some b => some ⟨u.world, u.skeleton, u.role, s!"via {u.bridge}: {u.standIn}",
      (if b.status == "literature" then .literature else .proof), u.bridge, u.profile, b.source⟩
  | none => none

/-- **Every use names a registered bridge and yields a well-formed entry.** -/
@[gaimua_req "GM-MCL-014"]
theorem derived_ok : derived.length = uses.length ∧ derived.all (entryOk Library.all) = true := by decide +kernel

end GaiMua.Method.Catalogue
