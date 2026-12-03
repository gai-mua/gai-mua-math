module

public import GaiMua.Core.Attack.Certified

/-!
# Pratt certificates: the computable checker (M5, D61, upgrade K2–K3; ring R1, layer L3)

The functions the kernel runs, without Mathlib, so the kernel's judge path keeps its imports: modular exponentiation
`powMod` (`powMod_eq`), the certificate checker `certPrimes`, the fast local data `localAtFast` (`localAtFast_eq`),
and the certified checker `checkLocalInvariantCert`. Their soundness against Mathlib (Lucas' theorem) is in
`GaiMua.Core.Attack.Pratt`.
-/

@[expose] public section

namespace GaiMua.Attack

/-- Modular exponentiation by squaring, with a fuel bound (structural recursion, so the kernel reduces it). -/
def powModF : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModF fuel a (e / 2) m
      if e % 2 = 0 then h * h % m else h * h % m * (a % m) % m

/-- Modular exponentiation by squaring. -/
def powMod (a e m : Nat) : Nat := powModF (e + 1) a e m

theorem powModF_eq : ∀ (fuel a e m : Nat), e < fuel → powModF fuel a e m = a ^ e % m
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, a, e, m, h => by
    simp only [powModF]
    by_cases h0 : e = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rw [powModF_eq fuel a (e / 2) m (by omega)]
      by_cases h2 : e % 2 = 0
      · simp only [h2, ↓reduceIte]
        have he : a ^ e = a ^ (e / 2) * a ^ (e / 2) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [he, Nat.mul_mod (a ^ (e / 2))]
      · simp only [h2, ↓reduceIte]
        have he : a ^ e = a ^ (e / 2) * a ^ (e / 2) * a := by
          rw [← Nat.pow_add, ← Nat.pow_succ]; congr 1; omega
        rw [he, Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2)), Nat.mul_mod (a ^ (e / 2))]

theorem powMod_eq (a e m : Nat) : powMod a e m = a ^ e % m := powModF_eq (e + 1) a e m (by omega)

/-- One entry of a Pratt certificate, given the primes accepted so far. -/
def checkEntry (known : List Nat) (p a : Nat) (fs : List (Nat × Nat)) : Bool :=
  2 ≤ p && fs.all (fun qe => known.contains qe.1) && (fs.map fun qe => qe.1 ^ qe.2).prod == p - 1 &&
    powMod a (p - 1) p == 1 && fs.all (fun qe => powMod a ((p - 1) / qe.1) p != 1)

/-- The primes accepted by a certificate, in order (`none` if an entry fails). -/
def certPrimesAux : List Nat → List (Nat × Nat × List (Nat × Nat)) → Option (List Nat)
  | known, [] => some known
  | known, (p, a, fs) :: rest => if checkEntry known p a fs then certPrimesAux (p :: known) rest else none

def certPrimes (c : List (Nat × Nat × List (Nat × Nat))) : Option (List Nat) := certPrimesAux [] c

/-! ## The local data with fast exponentiation -/

def legendreFast (u : Int) (p : Nat) : Int :=
  if powMod (u % (p : Int)).toNat ((p - 1) / 2) p == 1 then 1 else -1

theorem legendreFast_eq (u : Int) (p : Nat) : legendreFast u p = legendre u p := by
  simp [legendreFast, legendre, powMod_eq]

def hilbertFast (a b : Int) (p : Nat) : Int :=
  let (α, u) := splitP p a
  let (β, v) := splitP p b
  if p == 2 then
    sgn (xor (eps u && eps v) (xor (α % 2 == 1 && omega v) (β % 2 == 1 && omega u)))
  else
    sgn (α % 2 == 1 && β % 2 == 1 && (p - 1) / 2 % 2 == 1) * (if β % 2 == 1 then legendreFast u p else 1) *
      (if α % 2 == 1 then legendreFast v p else 1)

theorem hilbertFast_eq (a b : Int) (p : Nat) : hilbertFast a b p = hilbert a b p := by
  simp [hilbertFast, hilbert, legendreFast_eq]

def hasseFast : List Int → Nat → Int
  | [], _ => 1
  | a :: rest, p => (rest.map (hilbertFast a · p)).foldl (· * ·) 1 * hasseFast rest p

theorem hasseFast_eq : ∀ (f : List Int) (p : Nat), hasseFast f p = hasse f p
  | [], _ => rfl
  | a :: rest, p => by
    simp only [hasseFast, hasse, hilbertFast_eq, hasseFast_eq rest p]

def sqClassFast (d : Int) (p : Nat) : Nat × Int :=
  let (v, u) := splitP p d
  (v % 2, if p == 2 then u % 8 else legendreFast u p)

theorem sqClassFast_eq (d : Int) (p : Nat) : sqClassFast d p = sqClass d p := by
  simp [sqClassFast, sqClass, legendreFast_eq]

def localAtFast (f : List Int) (p : Nat) : Nat × (Nat × Int) × Int := (f.length, sqClassFast (disc f) p, hasseFast f p)

theorem localAtFast_eq (f : List Int) (p : Nat) : localAtFast f p = localAt f p := by
  simp [localAtFast, localAt, sqClassFast_eq, hasseFast_eq]

/-- The local-invariant checker with certified primes. -/
def checkLocalInvariantCert (f g : List Int) (primes : List Nat) (cert : List (Nat × Nat × List (Nat × Nat))) :
    Bool :=
  f.all (· != 0) && g.all (· != 0) && f.length == g.length && !primes.isEmpty &&
    (match certPrimes cert with
     | some ps => primes.all (ps.contains ·)
     | none => false) &&
    primes.all (fun p => localAtFast f p == localAtFast g p) && signs f != signs g

end GaiMua.Attack
