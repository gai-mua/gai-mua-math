module

public import GaiMua.Core.Attack.PrattCheck
public import Mathlib.NumberTheory.LucasPrimality

/-!
# Prime certificates and the local-invariant checker at large primes (M5, D61, upgrade K2–K3; ring R1, layer L3)

The checker `GaiMua.Attack.checkLocalInvariant` decides primality by enumeration (`isPrime`), and its Legendre
symbol raises to the power `(p − 1)/2` before reducing. Both are exact, and both stop working at primes of size
`10¹⁶` (P59 F4, P60 G2). This module adds a checker for large primes; the old one is not changed.

* `powMod` — modular exponentiation by squaring; `powMod_eq : powMod a e m = a ^ e % m`.
* **Pratt certificates**. A certificate is a list of entries `(p, a, [(q₁, e₁), …])`. An entry is accepted when:
  - `p − 1 = ∏ qᵢ^{eᵢ}`;
  - every `qᵢ` was accepted earlier in the list;
  - `a^{p−1} ≡ 1 (mod p)`;
  - `a^{(p−1)/qᵢ} ≢ 1 (mod p)` for every `i`.

  `certPrimes` returns the accepted primes. `certPrimes_sound`: every one of them is prime (Lucas' theorem, Mathlib
  `lucas_primality`). The recursion starts at `p = 2`, whose factor list is empty.
* `legendreFast`, `hilbertFast`, `hasseFast`, `localAtFast` — the same functions with `powMod`; `localAtFast_eq`:
  they agree with `localAt`.
* `checkLocalInvariantCert` — the checker with certified primes. `localInvariantCert_sound` concludes what
  `localInvariant_sound` concludes, and in addition that every listed prime is prime.
-/

@[expose] public section

namespace GaiMua.Attack

theorem zmod_pow_eq_one {p : Nat} (hp : 2 ≤ p) (a n : Nat) (h : a ^ n % p = 1) : ((a : ZMod p) ^ n) = 1 := by
  rw [← Nat.cast_pow]
  have h1 : (1 : Nat) % p = 1 := Nat.mod_eq_of_lt (by omega)
  rw [show ((1 : ZMod p)) = ((1 : Nat) : ZMod p) by simp, ZMod.natCast_eq_natCast_iff', h, h1]

theorem zmod_pow_ne_one {p : Nat} (hp : 2 ≤ p) (a n : Nat) (h : a ^ n % p ≠ 1) : ((a : ZMod p) ^ n) ≠ 1 := by
  rw [← Nat.cast_pow]
  have h1 : (1 : Nat) % p = 1 := Nat.mod_eq_of_lt (by omega)
  rw [show ((1 : ZMod p)) = ((1 : Nat) : ZMod p) by simp, Ne, ZMod.natCast_eq_natCast_iff', h1]
  exact h

/-- **One accepted entry is a prime.** -/
theorem checkEntry_sound (known : List Nat) (hk : ∀ q ∈ known, q.Prime) (p a : Nat) (fs : List (Nat × Nat))
    (h : checkEntry known p a fs = true) : p.Prime := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨hp2, hfk⟩, hprod⟩, hpow⟩, hne⟩ := h
  rw [powMod_eq] at hpow
  refine lucas_primality p (a : ZMod p) (zmod_pow_eq_one hp2 a _ hpow) ?_
  intro r hr hdvd
  rw [← hprod] at hdvd
  obtain ⟨x, hx, hrx⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hr)).mp hdvd
  obtain ⟨qe, hqe, rfl⟩ := List.mem_map.mp hx
  have hq : qe.1.Prime := hk _ (by simpa using hfk qe hqe)
  have hrq : r = qe.1 := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hrx)
  subst hrq
  have := hne qe hqe
  rw [powMod_eq] at this
  exact zmod_pow_ne_one hp2 a _ this

theorem certPrimesAux_sound : ∀ (c : List (Nat × Nat × List (Nat × Nat))) (known out : List Nat),
    (∀ q ∈ known, q.Prime) → certPrimesAux known c = some out → ∀ q ∈ out, q.Prime
  | [], known, out, hk, h => by
    simp only [certPrimesAux, Option.some.injEq] at h
    subst h; exact hk
  | (p, a, fs) :: rest, known, out, hk, h => by
    simp only [certPrimesAux] at h
    split_ifs at h with he
    have hp := checkEntry_sound known hk p a fs he
    exact certPrimesAux_sound rest (p :: known) out (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · exact hk q hq) h

/-- **Soundness of the certificates.** -/
@[gaimua_req "GM-PRP-007"]
theorem certPrimes_sound (c : List (Nat × Nat × List (Nat × Nat))) (out : List Nat) (h : certPrimes c = some out) :
    ∀ q ∈ out, q.Prime :=
  certPrimesAux_sound c [] out (by simp) h

/-- **Soundness of the certified `localInvariant` obstruction.** -/
@[gaimua_req "GM-PRP-007"]
theorem localInvariantCert_sound (f g : List Int) (primes : List Nat) (cert : List (Nat × Nat × List (Nat × Nat)))
    (h : checkLocalInvariantCert f g primes cert = true) :
    (∀ p ∈ primes, p.Prime) ∧ f.length = g.length ∧ (∀ p ∈ primes, localAt f p = localAt g p) ∧
      signs f ≠ signs g := by
  simp only [checkLocalInvariantCert, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hl⟩, _⟩, hc⟩, hp⟩, hs⟩ := h
  refine ⟨?_, hl, fun p hp' => by rw [← localAtFast_eq, ← localAtFast_eq]; exact hp p hp', hs⟩
  intro p hp'
  cases hcp : certPrimes cert with
  | none => rw [hcp] at hc; exact absurd hc (by simp)
  | some ps =>
    rw [hcp] at hc
    simp only [List.all_eq_true, List.contains_iff_mem] at hc
    exact certPrimes_sound cert ps hcp p (by simpa using hc p hp')

/-! ## Controls (decided by the kernel) -/

/-- The certificate of `7`: `6 = 2 · 3`, base `3`; with `2` (empty list) and `3` (`2 = 2`, base `2`). -/
@[gaimua_req "GM-PRP-007"]
theorem cert_seven : certPrimes [(2, 1, []), (3, 2, [(2, 1)]), (7, 3, [(2, 1), (3, 1)])] = some [7, 3, 2] := by
  decide

/-- A false certificate is refused: `9 − 1 = 2³`, but `2⁴ ≡ 7 (mod 9)`. -/
@[gaimua_req "GM-PRP-007"]
theorem cert_nine_refused : certPrimes [(2, 1, []), (9, 2, [(2, 3)])] = none := by decide

/-- The positive control at certified primes: `⟨1, 1⟩` and `⟨−1, −1⟩` agree at 3 and 7. -/
@[gaimua_req "GM-PRP-007"]
theorem localInvariantCert_positive :
    checkLocalInvariantCert [1, 1] [-1, -1] [3, 7] [(2, 1, []), (3, 2, [(2, 1)]), (7, 3, [(2, 1), (3, 1)])] =
      true := by decide

end GaiMua.Attack
