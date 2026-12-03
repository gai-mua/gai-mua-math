module

public import GaiMua.Core.Math.Finite

/-!
# The typed tilt/untilt correspondence at declared precision (ALG-062, `[GM-ALG-083]`)

The explicit example is `R = ℤ_p[p^{1/p^∞}]^∧`, whose tilt is `R♭ = 𝔽_p[[t^{1/p^∞}]]^∧` with `t = (p, p^{1/p}, …)♭`.

* An element of `R` modulo `p^N` is a finite sum `Σ c_e p^e` over exponents `e ∈ ℤ[1/p] ∩ [0, 1)` with coefficients
  modulo `p^N` (`RElt`): `p^e · p^f = p · p^{e+f-1}` when `e + f ≥ 1`.
* An element of `R♭` modulo `t^M` is a finite sum `Σ c_e t^e`, `e ∈ ℤ[1/p] ∩ [0, M)`, `c_e ∈ 𝔽_p` (`TElt`).
* **Tilt** (`tiltMod`): `R/p ≅ R♭/t`, `p^e ↦ t^e`, an exact correspondence at precision `p` and `t`.
* **Untilt** (`sharp`): `x^♯ ≡ (lift of x^{1/p^m} mod t)^{p^m} (mod p^{m+1})`. It needs `x` modulo `t^{p^m}`, so the
  precision of the input bounds the precision of the output; asking for more is refused (`F-HAP-PRECISION-ABSENT`).

**Why the result is independent of the lift** (`pow_lift`): if `p ∣ a − b` then `p^{m+1} ∣ a^{p^m} − b^{p^m}`. The
same argument holds in every commutative ring; the checker (`checkSharp`) recomputes the untilt with a second choice
of lift, so the certificate is the computation. The correspondence is bounded: it is never reported as an exact
inverse equivalence.
-/

@[expose] public section

namespace GaiMua.Math.Tilt

open Finite

/-! ## The precision lemma -/

/-- `Σ_{i<n} a^i b^{n-1-i}`. -/
def geom (a b : Int) : Nat → Int
  | 0 => 0
  | n + 1 => a * geom a b n + b ^ n

theorem geom_mul (a b : Int) : ∀ n, (a - b) * geom a b n = a ^ n - b ^ n
  | 0 => by simp [geom]
  | n + 1 => by
    have ih := geom_mul a b n
    simp only [geom, Int.pow_succ]
    grind

theorem geom_mod (a b : Int) : ∀ n, (a - b) ∣ geom a b (n + 1) - (n + 1 : Int) * b ^ n
  | 0 => by simp [geom]
  | n + 1 => by
    obtain ⟨k, hk⟩ := geom_mod a b n
    refine ⟨a * k + b ^ n * (n + 1 : Int), ?_⟩
    simp only [geom] at hk ⊢
    rw [Int.pow_succ]
    grind

/-- **If `p ∣ a − b` then `p^{m+1} ∣ a^{p^m} − b^{p^m}`**: the untilt modulo `p^{m+1}` does not depend on the lift. -/
@[gaimua_req "GM-ALG-083"]
theorem pow_lift (p : Nat) (a b : Int) (h : (p : Int) ∣ a - b) :
    ∀ m : Nat, (p : Int) ^ (m + 1) ∣ a ^ (p ^ m) - b ^ (p ^ m)
  | 0 => by simp only [Nat.pow_zero, Int.pow_one, Nat.zero_add]; exact h
  | m + 1 => by
    obtain ⟨k, hk⟩ := pow_lift p a b h m
    have hx : a ^ (p ^ (m + 1)) = (a ^ (p ^ m)) ^ p := by rw [Nat.pow_succ, Int.pow_mul]
    have hy : b ^ (p ^ (m + 1)) = (b ^ (p ^ m)) ^ p := by rw [Nat.pow_succ, Int.pow_mul]
    rw [hx, hy]
    generalize a ^ (p ^ m) = x at hk ⊢
    generalize b ^ (p ^ m) = y at hk ⊢
    cases p with
    | zero => simp
    | succ q =>
      obtain ⟨j, hj⟩ := geom_mod x y q
      rw [← geom_mul x y (q + 1), hk]
      have hg : geom x y (q + 1) = ((q + 1 : Nat) : Int) * (y ^ q + ((q + 1 : Nat) : Int) ^ m * k * j) := by
        rw [hk] at hj
        rw [Int.pow_succ] at hj
        push_cast at hj ⊢
        grind
      rw [hg]
      exact ⟨k * (y ^ q + ((q + 1 : Nat) : Int) ^ m * k * j), by rw [Int.pow_succ]; grind⟩

/-! ## The two rings -/

/-- `Σ c_e p^e`, exponents in `[0, 1)`, coefficients modulo `p^N`. -/
abbrev RElt := List (Rat × Int)

/-- `Σ c_e t^e`, coefficients in `𝔽_p`. -/
abbrev TElt := List (Rat × Nat)

def insertR (N : Int) (m : Rat × Int) : RElt → RElt
  | [] => [m]
  | (e, c) :: rest =>
    if m.1 == e then (e, (c + m.2) % N) :: rest
    else if m.1 < e then m :: (e, c) :: rest
    else (e, c) :: insertR N m rest

/-- Combine like exponents, reduce modulo `p^N`, drop zeros, sorted by exponent. -/
def normR (N : Int) (x : RElt) : RElt :=
  ((x.foldl (fun acc m => insertR N (m.1, m.2 % N) acc) []).map fun (e, c) => (e, c % N)).filter (·.2 != 0)

def mulMono (p : Nat) (a b : Rat × Int) : Rat × Int :=
  let e := a.1 + b.1
  if e ≥ 1 then (e - 1, a.2 * b.2 * p) else (e, a.2 * b.2)

def mulR (p : Nat) (N : Int) (x y : RElt) : RElt := normR N (x.flatMap fun a => y.map (mulMono p a))

def powR (p : Nat) (N : Int) (x : RElt) : Nat → RElt
  | 0 => [(0, 1 % N)]
  | n + 1 => mulR p N (powR p N x n) x

def well (p : Nat) (x : TElt) : Bool := x.all fun (e, c) => decide (0 ≤ e) && decide (c < p)

/-- **Tilt**: `R/p ≅ R♭/t`, `p^e ↦ t^e`. -/
def tiltMod (p : Nat) (x : RElt) : TElt :=
  (normR p x).filterMap fun (e, c) => if decide (e < 1) then some (e, (c % p).toNat) else none

/-- The lift of `x^{1/p^m}` modulo `t`, with the coefficients lifted by `lift`. -/
def rootLift (p m : Nat) (lift : Nat → Int) (x : TElt) : RElt :=
  x.filterMap fun (e, c) => let f := e / ((p ^ m : Nat) : Rat); if decide (f < 1) then some (f, lift c) else none

/-- **Untilt** modulo `p^{m+1}`, computed with a given lift of the coefficients. -/
def sharpWith (p m : Nat) (lift : Nat → Int) (x : TElt) : RElt :=
  powR p ((p : Int) ^ (m + 1)) (rootLift p m lift x) (p ^ m)

def sharp (p m : Nat) (x : TElt) : RElt := sharpWith p m (fun c => c) x

/-- The direction of a request, typed. -/
inductive Direction where
  | tilt | untilt
  deriving DecidableEq, Repr

/-- The correspondence at declared precision: the input precision bounds the output precision. -/
def correspond (p : Nat) (dir : Direction) (precision : Nat) (inputPrecision : Nat) (x : TElt) (y : RElt) :
    R (Sum TElt RElt) := do
  need (p ≥ 2) "F-HAP-PRECISION-ABSENT" "the residue characteristic is a prime p ≥ 2"
  match dir with
  | .tilt =>
    need (precision == 1) "F-HAP-PRECISION-ABSENT" "the tilt is exact modulo p and t only; a higher precision is not a tilt"
    pure (.inl (tiltMod p y))
  | .untilt =>
    need (well p x) "F-HAP-PRECISION-ABSENT" "a tilted element has exponents in ℤ[1/p]≥0 and coefficients in 𝔽_p"
    need (p ^ (precision - 1) ≤ inputPrecision && precision ≥ 1) "F-HAP-PRECISION-ABSENT"
      s!"the untilt modulo p^{precision} needs the input modulo t^{p ^ (precision - 1)}; it is known modulo t^{inputPrecision}"
    pure (.inr (sharp p (precision - 1) x))

/-- The checker: the untilt is recomputed with another lift of every coefficient and agrees (`pow_lift`). -/
def checkSharp (p m : Nat) (x : TElt) (claimed : RElt) : Bool :=
  sharp p m x == claimed && sharpWith p m (fun c => (c : Int) + p) x == claimed

/-- Multiplicativity of the untilt on a supplied pair, checked. -/
def mulT (p : Nat) (M : Rat) (x y : TElt) : TElt :=
  let raw := x.flatMap fun (e, c) => y.map fun (f, d) => (e + f, (c * d) % p)
  let merged := raw.foldl (fun acc (e, c) => match acc.lookup e with
    | some d => (acc.filter (·.1 != e)) ++ [(e, (c + d) % p)]
    | none => acc ++ [(e, c)]) []
  merged.filter fun (e, c) => c != 0 && decide (e < M)

def checkMultiplicative (p m : Nat) (M : Rat) (x y : TElt) : Bool :=
  sharp p m (mulT p M x y) == mulR p ((p : Int) ^ (m + 1)) (sharp p m x) (sharp p m y)

namespace Example

/-- `t^{1/2}` in `𝔽_2[[t^{1/2^∞}]]`, untilted modulo `4`: `(p^{1/4})^2 = p^{1/2}`. -/
example : sharp 2 1 [(1 / 2, 1)] = [(1 / 2, 1)] := by decide +kernel
example : checkSharp 2 1 [(1 / 2, 1)] [(1 / 2, 1)] = true := by decide +kernel
/-- `(1 + t^{1/2})^♯ ≡ (1 + p^{1/4})^2 = 1 + 2 p^{1/4} + p^{1/2} (mod 4)`. -/
example : sharp 2 1 [(0, 1), (1 / 2, 1)] = [(0, 1), (1 / 4, 2), (1 / 2, 1)] := by decide +kernel
/-- The untilt is not additive: `1^♯ + (t^{1/2})^♯ = 1 + p^{1/2}` differs from `(1 + t^{1/2})^♯`. -/
example : sharp 2 1 [(0, 1), (1 / 2, 1)] ≠ [(0, 1), (1 / 2, 1)] := by decide +kernel
/-- The tilt of `1 + p^{1/2} + 2 p^{1/4}` modulo `p` is `1 + t^{1/2}`. -/
example : tiltMod 2 [(0, 1), (1 / 4, 2), (1 / 2, 1)] = [(0, 1), (1 / 2, 1)] := by decide +kernel

end Example

end GaiMua.Math.Tilt
