module

public import GaiMua.Core.Kernel.LinAlg
public import GaiMua.Req

/-!
# Certified obstructions of the local attack engine (M3.5-4): the two new branches

The local attack engine (M3.5-PLAN §3, M3.5-4) keeps two kinds of failure apart. A **diagnostic** is what Lean said
when a candidate failed; it is a hint for the next attempt and never enters the obstruction ledger. A **certified
obstruction** is a certificate accepted by a checker of ring R1, with a soundness theorem saying what it excludes.
Four branches reuse certificates the engine already has — a refutation the kernel checks (`check` of the negation), an
exponent barrier (`GaiMua.Method.assess_barrier_sound`), a role gap (`GaiMua.Method.gap_iff`), a cohomological
obstruction (`GaiMua.Obstruction.head_sound`, `GaiMua.Relative.relative_obstruction_sound`). This module adds the two
branches the standard conjectures need (M3.5-PLAN §6, M5-PLAN §1.3), both over ℚ and both exact.

**`span` — a missing cycle (LT-C, the geometric summit).** Lefschetz's conjecture B asks for an algebraic
correspondence inverting `L^{d−i}`; a search builds it as a ℚ-combination of known correspondences. When the target
is not in their span, a dual vector `w` orthogonal to every generator with `⟨t, w⟩ ≠ 0` certifies it
(`span_sound`): no combination of these generators reaches the target, so a new cycle — a new generator of the
world — is needed. The certificate names what is missing; it says nothing about cycles outside the list.

**`localInvariant` — local data that do not decide positivity (LT-Q, the arithmetic summit).** The Hodge-type
conjecture in characteristic p asks for the signature of the intersection form on codimension-2 cycles; Ancona's
proof for abelian fourfolds reads the signature off local invariants through a product formula, which works for
rank-2 pieces. The certificate is two diagonal forms over ℚ with the same rank and, at every listed prime, the same
discriminant square class and Hasse invariant, but different signatures (`localInvariant_sound`): the listed local
data do not determine the signature. The functions are the standard formulas — the Hilbert symbol
`(a, b)_p = (−1)^{αβε(p)} (u/p)^β (v/p)^α` for odd `p` and `(−1)^{ε(u)ε(v) + αω(v) + βω(u)}` at 2, with
`a = p^α u`, `b = p^β v` (Serre, *A Course in Arithmetic*, Ch. III, Thm. 1); that they compute the Hilbert symbol of
ℚ_p is theory this module does not prove (its alignment with Mathlib is M5-1). The theorem is exactly what the
checker decides: equal listed data, different signs.
-/

@[expose] public section

namespace GaiMua.Attack

open GaiMua.LinAlg

/-! ## `span`: a dual certificate of non-membership in a span -/

/-- The certificate that the target `t` is not a ℚ-combination of the generators `ks` (vectors of length `n`): a
vector `w` of length `n` orthogonal to every generator and not to the target. -/
def checkSpan (ks : List Vec) (n : Nat) (t w : Vec) : Bool :=
  ks.all (·.length == n) && t.length == n && w.length == n && ks.all (fun g => dot g w == 0) && dot t w != 0

/-- **Soundness of the `span` obstruction.** An accepted dual vector excludes every combination of the generators:
no coefficient vector `c` gives `Σ cᵢ kᵢ = t`. -/
@[gaimua_req "GM-PRP-006"]
theorem span_sound (ks : List Vec) (n : Nat) (t w : Vec) (h : checkSpan ks n t w = true) :
    ∀ c : Vec, c.length = ks.length → combo ks c n ≠ t := by
  intro c hc heq
  simp only [checkSpan, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hks, _ht⟩, hw⟩, horth⟩, hne⟩ := h
  have hrows : ∀ r ∈ ks, r.length = w.length := fun r hr => by rw [hks r hr, hw]
  have key := dot_mulVec ks c w hrows hc.symm
  have hz : isZero (mulVec ks w) = true := by
    simp only [isZero, mulVec, List.all_map, List.all_eq_true, Function.comp_apply, beq_iff_eq]
    exact horth
  have h0 : dot c (mulVec ks w) = 0 := by rw [dot_comm]; exact dot_zero_of_isZero _ _ hz
  rw [h0, hw] at key
  apply hne
  rw [← heq]
  exact key.symm

/-! ## `localInvariant`: equal local data, different signatures -/

/-- `true` when `p` is a prime number (trial division). -/
def isPrime (p : Nat) : Bool := 2 ≤ p && (List.range (p + 1)).all fun d => d < 2 || p < d * d || p % d != 0

/-- `(α, u)` with `a = p^α u` and `p ∤ u`, for `a ≠ 0`; `fuel` bounds the number of divisions. -/
def splitFuel (p : Nat) : Nat → Int → Nat × Int
  | 0, a => (0, a)
  | fuel + 1, a =>
    if a != 0 && a % (p : Int) == 0 then
      let r := splitFuel p fuel (a / (p : Int))
      (r.1 + 1, r.2)
    else (0, a)

def splitP (p : Nat) (a : Int) : Nat × Int := splitFuel p a.natAbs a

/-- The Legendre symbol of a unit `u` modulo an odd prime `p`, by Euler's criterion. -/
def legendre (u : Int) (p : Nat) : Int :=
  if ((u % (p : Int)).toNat ^ ((p - 1) / 2)) % p == 1 then 1 else -1

def sgn (b : Bool) : Int := if b then -1 else 1

/-- `ε(u) = (u − 1)/2 mod 2` and `ω(u) = (u² − 1)/8 mod 2`, for an odd `u`. -/
def eps (u : Int) : Bool := u % 4 == 3
def omega (u : Int) : Bool := u % 8 == 3 || u % 8 == 5

/-- The Hilbert symbol `(a, b)_p` of nonzero integers, by the formulas of Serre, Ch. III, Thm. 1. -/
def hilbert (a b : Int) (p : Nat) : Int :=
  let (α, u) := splitP p a
  let (β, v) := splitP p b
  if p == 2 then
    sgn (xor (eps u && eps v) (xor (α % 2 == 1 && omega v) (β % 2 == 1 && omega u)))
  else
    sgn (α % 2 == 1 && β % 2 == 1 && (p - 1) / 2 % 2 == 1) * (if β % 2 == 1 then legendre u p else 1) *
      (if α % 2 == 1 then legendre v p else 1)

/-- The square class of a nonzero `d` in `ℚ_p^×`: the parity of its valuation and the class of its unit part
(the Legendre symbol for odd `p`, the residue mod 8 at 2). -/
def sqClass (d : Int) (p : Nat) : Nat × Int :=
  let (v, u) := splitP p d
  (v % 2, if p == 2 then u % 8 else legendre u p)

/-- The Hasse invariant `∏_{i<j} (aᵢ, aⱼ)_p` of the diagonal form `⟨a₁, …, aₙ⟩`. -/
def hasse : List Int → Nat → Int
  | [], _ => 1
  | a :: rest, p => (rest.map (hilbert a · p)).foldl (· * ·) 1 * hasse rest p

def disc (f : List Int) : Int := f.foldl (· * ·) 1

/-- The local data of a diagonal form at `p`: rank, discriminant square class, Hasse invariant. -/
def localAt (f : List Int) (p : Nat) : Nat × (Nat × Int) × Int := (f.length, sqClass (disc f) p, hasse f p)

/-- The signature `(s₊, s₋)` of a nondegenerate diagonal form. -/
def signs (f : List Int) : Nat × Nat := ((f.filter (0 < ·)).length, (f.filter (· < 0)).length)

def checkLocalInvariant (f g : List Int) (primes : List Nat) : Bool :=
  f.all (· != 0) && g.all (· != 0) && f.length == g.length && !primes.isEmpty && primes.all isPrime &&
    primes.all (fun p => localAt f p == localAt g p) && signs f != signs g

/-- **Soundness of the `localInvariant` obstruction.** An accepted pair of forms has the same rank and the same local
data at every listed prime, and different signatures: these local data do not determine the signature. -/
@[gaimua_req "GM-PRP-007"]
theorem localInvariant_sound (f g : List Int) (primes : List Nat) (h : checkLocalInvariant f g primes = true) :
    f.length = g.length ∧ (∀ p ∈ primes, localAt f p = localAt g p) ∧ signs f ≠ signs g := by
  simp only [checkLocalInvariant, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hl⟩, _⟩, _⟩, hp⟩, hs⟩ := h
  exact ⟨hl, hp, hs⟩

/-! ## Controls (decided by the kernel) -/

/-- `(−1, −1)_2 = −1` and `(−1, −1)_p = 1` at odd primes: the quaternions ramify at 2 (and ∞) only. -/
@[gaimua_req "GM-PRP-007"]
theorem hilbert_quaternions : hilbert (-1) (-1) 2 = -1 ∧ hilbert (-1) (-1) 3 = 1 ∧ hilbert (-1) (-1) 5 = 1 := by
  decide

/-- `(a, −a)_p = 1`, at `a = 3, 5` and `p = 3, 5`. -/
@[gaimua_req "GM-PRP-007"]
theorem hilbert_a_neg_a : hilbert 3 (-3) 3 = 1 ∧ hilbert 5 (-5) 5 = 1 ∧ hilbert 5 (-5) 3 = 1 := by decide

/-- The positive control: `⟨1, 1⟩` and `⟨−1, −1⟩` agree at 3, 5 and 7 but have signatures `(2, 0)` and `(0, 2)`. -/
@[gaimua_req "GM-PRP-007"]
theorem localInvariant_positive : checkLocalInvariant [1, 1] [-1, -1] [3, 5, 7] = true := by decide

/-- The negative control: with 2 among the primes the same pair is refused — the Hasse invariants differ at 2. -/
@[gaimua_req "GM-PRP-007"]
theorem localInvariant_negative : checkLocalInvariant [1, 1] [-1, -1] [2, 3, 5] = false := by decide

/-- The positive control of `span`: `(0, 0, 1)` is not a combination of `(1, 0, 0)` and `(0, 1, 0)`. -/
@[gaimua_req "GM-PRP-006"]
theorem span_positive : checkSpan [[1, 0, 0], [0, 1, 0]] 3 [0, 0, 1] [0, 0, 1] = true := by decide +kernel

/-- The negative control of `span`: `(1, 1, 0)` is in the span, and the vector `(0, 0, 1)` does not separate it. -/
@[gaimua_req "GM-PRP-006"]
theorem span_negative : checkSpan [[1, 0, 0], [0, 1, 0]] 3 [1, 1, 0] [0, 0, 1] = false := by decide +kernel

end GaiMua.Attack
