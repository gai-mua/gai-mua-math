module

public import GaiMua.Core.Universe.Boundary
public import GaiMua.Core.Math.Galois

/-!
# Point counts of elliptic curves over a field the engine writes (M4-8, campaign K3)

The engine writes the field `𝔽_{p^k}` as an algebra over `𝔽_p` by structure constants (the basis `1, x, …, x^{k−1}`
modulo a polynomial it chooses). The kernel decides two things on that algebra and nothing else:

* `isField` — every nonzero element has an inverse, found by exhaustion over the `p^k` elements (`isField_sound`):
  the algebra is a field, whatever polynomial the engine chose;
* `count` — the number of affine solutions of `y² = x³ + a x + b`, by exhaustion over pairs, plus the point at
  infinity (`count_spec`): the counts are the kernel's.

The laws the engine reads from the counts — the recurrence of `s_k = p^k + 1 − N_k`, the Hasse bound — are
conjectures with falsifiers; this module states none of them.
-/

@[expose] public section

namespace GaiMua.Discover.Count

open GaiMua.Galois

/-- All coordinate vectors of `𝔽_p^n`. -/
def elements (p : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (List.range p).flatMap fun c => (elements p n).map (c :: ·)

def isZero (v : List Nat) : Bool := v.all (· == 0)

/-- Every nonzero element of the algebra has an inverse in it. -/
def isField (A : Algebra) : Bool :=
  let es := elements A.p A.n
  es.all fun x => isZero x || es.any fun y => A.mulV x y == A.unit

/-- **A field, decided by exhaustion.** -/
@[gaimua_req "GM-TGD-006"]
theorem isField_sound {A : Algebra} (h : isField A = true) :
    ∀ x ∈ elements A.p A.n, isZero x = false → ∃ y ∈ elements A.p A.n, A.mulV x y = A.unit := by
  intro x hx hz
  simp only [isField, List.all_eq_true] at h
  have := h x hx
  simp only [hz, Bool.false_or, List.any_eq_true, beq_iff_eq] at this
  exact this

/-- `x³ + a x + b` in the algebra. -/
def rhs (A : Algebra) (a b x : List Nat) : List Nat :=
  A.vadd (A.vadd (A.mulV (A.mulV x x) x) (A.mulV a x)) b

/-- The number of points of `y² = x³ + a x + b` over the algebra, with the point at infinity. -/
def count (A : Algebra) (a b : List Nat) : Nat :=
  let es := elements A.p A.n
  (es.map fun x => (es.filter fun y => A.mulV y y == rhs A a b x).length).sum + 1

/-- **What the kernel counts.** -/
@[gaimua_req "GM-TGD-006"]
theorem count_spec (A : Algebra) (a b : List Nat) :
    count A a b = ((elements A.p A.n).flatMap fun x => (elements A.p A.n).filterMap fun y =>
      if A.mulV y y == rhs A a b x then some (x, y) else none).length + 1 := by
  simp only [count, List.length_flatMap]
  congr 2
  apply List.map_congr_left
  intro x _
  rw [List.length_filterMap_eq_countP, ← List.countP_eq_length_filter]
  congr 1
  funext y
  split <;> simp_all

/-- The squares `y²` of every element, computed once. -/
def squares (A : Algebra) : List (List Nat) := (elements A.p A.n).map fun y => A.mulV y y

/-- The count, reading the squares from the table: `#{y : y² = v}` is the multiplicity of `v` in `squares`. -/
def countFast (A : Algebra) (a b : List Nat) : Nat :=
  let sq := squares A
  ((elements A.p A.n).map fun x => sq.count (rhs A a b x)).sum + 1

/-- **The fast count is the count.** -/
@[gaimua_req "GM-TGD-006"]
theorem countFast_eq (A : Algebra) (a b : List Nat) : countFast A a b = count A a b := by
  simp only [countFast, count, squares]
  congr 2
  apply List.map_congr_left
  intro x _
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  congr 1

/-- `𝔽₉ = 𝔽₃[x]/(x² + 1)`: `x · x = −1 = 2`. -/
def f9 : Algebra := ⟨3, 2, [[[1, 0], [0, 1]], [[0, 1], [2, 0]]], [1, 0]⟩

/-- Controls: `𝔽₉` is a field; `𝔽₃[x]/(x²)` is not; `y² = x³ + x` has 4 points over `𝔽₅` (Chapter 87's curve). -/
theorem controls :
    isField f9 = true ∧ isField ⟨3, 2, [[[1, 0], [0, 1]], [[0, 1], [0, 0]]], [1, 0]⟩ = false ∧
    count ⟨5, 1, [[[1]]], [1]⟩ [1] [0] = 4 := by
  decide +kernel

end GaiMua.Discover.Count
