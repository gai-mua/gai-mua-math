module

public import GaiMua.Core.Universe.Boundary
public import GaiMua.Core.Math.Galois

/-!
# The twist of a Kummer class: a root adjoined by the engine (M4-8, rung R-2; `[GM-TGD-006]`)

Over `𝔽_p`, the equation `x² = d` without a solution is a nonzero class: `d` is not in the image of squaring, decided
by exhaustion (`GaiMua.Galois.noRoot_sound`). Its generation space contains `twist` — one new coordinate whose
square is the class. The engine writes the twisted algebra itself, by structure constants on a basis it chooses; the
kernel decides, on that algebra and the element the engine names as the new coordinate:

* `kummer` — the class is nonzero (no residue squares to `d`), or it splits, with a root as witness;
* `rootChecks` — the named element squares to `d · 1`, Frobenius (the `p`-th power, iterated products) sends it to its
  negative and its negative back to it, and it differs from its negative (`rootChecks_sound`): the two roots exist in
  the algebra and Frobenius exchanges them.

Étaleness is ALG-027 (`GaiMua.Galois.checkEtale`), judged separately. Nothing here builds the algebra: the
prewritten extension of K2 (`quadratic_extension`) is not used.
-/

@[expose] public section

namespace GaiMua.Discover.Adjoin

open GaiMua.Galois Check Identity Universe

/-- The class of `d` modulo squares in `𝔽_p`: `none` when it is nonzero (no residue squares to `d`), `some r` with a
root `r` when it splits. -/
def kummer (p d : Nat) : Option Nat := (List.range p).find? fun a => (a * a) % p == d % p

/-- **A nonzero class is certified by exhaustion.** -/
@[gaimua_req "GM-TGD-006"]
theorem kummer_none {p d : Nat} (h : kummer p d = none) : ∀ a < p, (a * a) % p ≠ d % p := by
  intro a ha heq
  have := List.find?_eq_none.mp h a (List.mem_range.mpr ha)
  simp [heq] at this

/-- **A split class has a root.** -/
@[gaimua_req "GM-TGD-006"]
theorem kummer_some {p d r : Nat} (h : kummer p d = some r) : (r * r) % p = d % p := by
  have := List.find?_some h
  simpa using this

/-- `x^e` in the algebra, by iterated products from the unit. -/
def pow (A : Algebra) (x : List Nat) (e : Nat) : List Nat := (List.range e).foldl (fun acc _ => A.mulV acc x) A.unit

def neg (A : Algebra) (x : List Nat) : List Nat := (List.range A.n).map fun k => (A.p - x.getD k 0 % A.p) % A.p

/-- The checks on the element `t` the engine names as the new coordinate. -/
def rootChecks (A : Algebra) (d : Nat) (t : List Nat) : List (String × Bool) :=
  [("t^2 = d", A.mulV t t == A.smulV d A.unit),
   ("frobenius fixes 1", pow A A.unit A.p == A.unit),
   ("frobenius(t) = -t", pow A t A.p == neg A t),
   ("frobenius(-t) = t", pow A (neg A t) A.p == (List.range A.n).map fun k => t.getD k 0 % A.p),
   ("t != -t", (List.range A.n).map (fun k => t.getD k 0 % A.p) != neg A t)]

/-- **The roots and their exchange.** Every check passing gives `t² = d` and Frobenius exchanging `t` and `−t`. -/
@[gaimua_req "GM-TGD-006"]
theorem rootChecks_sound {A : Algebra} {d : Nat} {t : List Nat} (h : (rootChecks A d t).all (·.2) = true) :
    A.mulV t t = A.smulV d A.unit ∧ pow A t A.p = neg A t ∧ pow A (neg A t) A.p = (List.range A.n).map
      (fun k => t.getD k 0 % A.p) := by
  simp only [rootChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-! ## Controls (decided by the kernel) -/

/-- The engine's twist of the class of `3` over `𝔽₇`: basis `(1, t)`, `t · t = 3 · 1`. -/
def twist73 : Algebra := ⟨7, 2, [[[1, 0], [0, 1]], [[0, 1], [3, 0]]], [1, 0]⟩

/-- `3` is not a square mod 7, `2` is (`3² = 2`); on the twisted algebra the root checks pass; with the wrong class
(`t² = 2`, a split class) Frobenius fixes `t`, so the exchange fails. -/
@[gaimua_req "GM-TGD-006"]
theorem controls :
    kummer 7 3 = none ∧ kummer 7 2 = some 3 ∧
    (rootChecks twist73 3 [0, 1]).all (·.2) = true ∧
    (rootChecks ⟨7, 2, [[[1, 0], [0, 1]], [[0, 1], [2, 0]]], [1, 0]⟩ 2 [0, 1]).all (·.2) = false := by
  decide +kernel

end GaiMua.Discover.Adjoin
