import GaiMua.Research.StandardConjectures.Sl2Unique
import GaiMua.Core.Base.Motivic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# The two summits, stated faithfully (M5-0, T0)

The statements of the M5 targets, over structures that carry exactly the data the conjectures speak of.

**The geometric summit (B).** `LWorld K` is the cohomology `H` of a smooth projective variety of dimension `d` over a
field of characteristic zero, with:
* the degree operator `h`, acting on `Hⁱ` as `i − d`; the `Hⁱ` span `H` (`graded`);
* the Lefschetz operator `L`;
* its dual `Λ`, with `(h, L, Λ)` an `sl₂`-triple (hard Lefschetz).
By `lambda_unique`, `Λ` is determined by `h` and `L`: it is not a free datum. `Alg` is the algebra of operators given
by algebraic correspondences; it contains `L` (the class of a hyperplane section on the diagonal).

* `B` — the operator form: `Λ ∈ Alg`;
* `Bdeg i` — the form of Charles–Markman, Conjecture 2.1: an algebraic operator of pure degree (it maps `H^{2d−i}`
  into `Hⁱ`, as the class of a cycle of codimension `i` on `X × X` does) inverting `L^{d−i} : Hⁱ → H^{2d−i}`;
* `Bnum` — the numerical shadow: `Λ` agrees with an algebraic operator modulo the radical of the trace pairing on
  `Alg`. It is weaker than `B` (`B_imp_Bnum`); the adversarial tests separate the two.

**The arithmetic summit (Hodge type).** `NRing` is the ring of algebraic cycles modulo numerical equivalence of a
smooth projective variety of dimension `d` (over any field), with `ℚ` coefficients: graded in codimension
(`gr`), with the degree map on `gr d` and the class `L` of a hyperplane section; `num` is numerical equivalence
(the intersection pairing `grᵏ × gr^{d−k} → ℚ` has no kernel). For `2n ≤ d`:
* `prim n a` — `a ∈ grⁿ` is primitive: `L^{d−2n+1} a = 0`;
* `q n a b = (−1)ⁿ deg(a b L^{d−2n})`;
* `HodgeType n` — `q n` is positive definite on primitive classes (Ancona, *Standard conjectures for abelian
  fourfolds*, Conj. 1.2).

The summits themselves are statements about the structures attached to every variety of the declared kind: for the
geometric summit, `B` for the world of every complex fourfold (`d = 4`), in degree `i = 2` (`Bdeg 2`, codimension 2,
the target G2) and in full; for the arithmetic summit, `HodgeType 2` for the numerical ring of every fourfold over a
field of characteristic `p` (A4). Attaching a structure to a variety is the realization (Weil cohomology, cycle
classes, intersection theory), a literature interface: it is not constructed here, and nothing here asserts any
summit.
-/

set_option linter.unusedSectionVars false

namespace GaiMua.Research.StandardConjectures

attribute [local instance] LieRing.ofAssociativeRing

/-! ## The geometric summit -/

/-- The cohomology of a smooth projective variety in characteristic zero, with its Lefschetz triple and its algebraic
operators. -/
structure LWorld (K : Type*) [Field K] where
  H : Type*
  [grp : AddCommGroup H]
  [mod : Module K H]
  [fd : FiniteDimensional K H]
  d : ℕ
  h : Module.End K H
  L : Module.End K H
  Λ : Module.End K H
  triple : IsSl2Triple h L Λ
  graded : ∀ v : H, v ∈ ⨆ i ∈ Finset.range (2 * d + 1), Module.End.eigenspace h ((i : K) - d)
  Alg : Subalgebra K (Module.End K H)
  L_alg : L ∈ Alg

attribute [instance] LWorld.grp LWorld.mod LWorld.fd

variable {K : Type*} [Field K]

namespace LWorld

variable (W : LWorld K)

/-- `Hⁱ`: the eigenspace of the degree operator for `i − d`. -/
def Hdeg (i : ℕ) : Submodule K W.H := Module.End.eigenspace W.h ((i : K) - W.d)

/-- **The Lefschetz standard conjecture B, operator form**: the dual Lefschetz operator is algebraic. -/
def B : Prop := W.Λ ∈ W.Alg

/-- **B in degree `i`** (Charles–Markman, Conj. 2.1): an algebraic operator mapping `H^{2d−i}` into `Hⁱ` and inverse
to `L^{d−i} : Hⁱ → H^{2d−i}` there. -/
def Bdeg (i : ℕ) : Prop :=
  i ≤ W.d ∧ ∃ u ∈ W.Alg,
    (∀ y ∈ W.Hdeg (2 * W.d - i), u y ∈ W.Hdeg i) ∧
    (∀ x ∈ W.Hdeg i, u ((W.L ^ (W.d - i)) x) = x) ∧
    (∀ y ∈ W.Hdeg (2 * W.d - i), (W.L ^ (W.d - i)) (u y) = y)

/-- B in every degree. -/
def Bfull : Prop := ∀ i ≤ W.d, W.Bdeg i

/-- **The numerical shadow of B**: `Λ` is algebraic modulo the radical of the trace pairing on `Alg`. -/
def Bnum : Prop := ∃ u ∈ W.Alg, ∀ v ∈ W.Alg, LinearMap.trace K W.H ((u - W.Λ) * v) = 0

/-- The underlying structure of the M4.5 base (`GaiMua.Base.WeilCohomology.Weil`), with this world's `Λ`. -/
def toWeil : GaiMua.Base.WeilCohomology.Weil K where
  H := W.H
  Alg := W.Alg
  L := W.L
  Λ := W.Λ
  L_alg := W.L_alg

/-- The base's B is this world's B. -/
theorem B_toWeil : GaiMua.Base.WeilCohomology.B W.toWeil ↔ W.B := Iff.rfl

theorem B_imp_Bnum (hB : W.B) : W.Bnum := ⟨W.Λ, hB, fun v _ => by simp⟩

end LWorld

variable [CharZero K]

/-- **B does not depend on a choice of `Λ`.** Any operator completing `(h, L)` to an `sl₂`-triple is `Λ`; so B is a
property of `(H, h, L, Alg)` alone. -/
theorem LWorld.B_iff_of_triple (W : LWorld K) {Λ' : Module.End K W.H} (t : IsSl2Triple W.h W.L Λ') :
    W.B ↔ Λ' ∈ W.Alg := by
  unfold LWorld.B
  rw [lambda_unique W.triple t]

/-! ## The arithmetic summit -/

/-- The ring of algebraic cycles modulo numerical equivalence of a smooth projective variety of dimension `d`,
with `ℚ` coefficients, graded by codimension, with its degree map and the class of a hyperplane section. -/
structure NRing where
  A : Type*
  [ring : CommRing A]
  [alg : Algebra ℚ A]
  [fd : FiniteDimensional ℚ A]
  d : ℕ
  gr : ℕ → Submodule ℚ A
  one_gr : (1 : A) ∈ gr 0
  mul_gr : ∀ (i j : ℕ) (a b : A), a ∈ gr i → b ∈ gr j → a * b ∈ gr (i + j)
  top : ∀ k, d < k → gr k = ⊥
  deg : A →ₗ[ℚ] ℚ
  deg_gr : ∀ (k : ℕ) (a : A), a ∈ gr k → k ≠ d → deg a = 0
  L : A
  L_gr : L ∈ gr 1
  num : ∀ k ≤ d, ∀ a ∈ gr k, (∀ b ∈ gr (d - k), deg (a * b) = 0) → a = 0

attribute [instance] NRing.ring NRing.alg NRing.fd

namespace NRing

variable (R : NRing)

/-- A primitive class of codimension `n`. -/
def prim (n : ℕ) (a : R.A) : Prop := a ∈ R.gr n ∧ R.L ^ (R.d + 1 - 2 * n) * a = 0

/-- The Hodge–Riemann form in codimension `n`: `(−1)ⁿ deg(a b L^{d−2n})`. -/
def q (n : ℕ) (a b : R.A) : ℚ := (-1) ^ n * R.deg (a * b * R.L ^ (R.d - 2 * n))

/-- **The Hodge-type standard conjecture in codimension `n`**: `q n` is positive definite on primitive classes. -/
def HodgeType (n : ℕ) : Prop := 2 * n ≤ R.d → ∀ a, R.prim n a → a ≠ 0 → 0 < R.q n a a

/-- In every codimension. -/
def HodgeAll : Prop := ∀ n, R.HodgeType n

end NRing

/-! ## The summits as targets (statements about the realizations, which are literature interfaces) -/

/-- **G2**: for a world of a fourfold, B in degree 2. -/
def SummitG2 (W : LWorld K) : Prop := W.d = 4 → W.Bdeg 2

/-- **G3**: for a world of a fourfold, B in degree 3. -/
def SummitG3 (W : LWorld K) : Prop := W.d = 4 → W.Bdeg 3

/-- **A4**: for the numerical ring of a fourfold, the Hodge-type conjecture in codimension 2. -/
def SummitA4 (R : NRing) : Prop := R.d = 4 → R.HodgeType 2

end GaiMua.Research.StandardConjectures
