module

public import GaiMua.Core.Bytes.Sha512

/-!
# Ed25519 signature verification (RFC 8032 §5.1.7), in the trusted kernel

An authority's decision reaches the kernel as bytes signed with the authority's key; the kernel verifies the
signature itself rather than trusting a caller's report that it was checked. The implementation follows
RFC 8032 §5.1 with extended coordinates over `p = 2²⁵⁵ − 19`; arithmetic is on `Nat` modulo `p`, every loop runs
over a fixed bit range, and no recursion is well-founded. Verification is the cofactorless equation
`[S]B = R + [k]A` with `k = SHA-512(R ‖ A ‖ M) mod L`, `S < L` required, and the encodings of `A` and `R` required to
decode (canonical `y < p`, and `x = 0` never with the sign bit set). Conformance is checked against RFC 8032 test 1
and against an independent implementation (Python `cryptography`) on random keys, messages and tamperings.
-/

@[expose] public section

namespace GaiMua.Ed25519

def p : Nat := 2 ^ 255 - 19
def L : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

def add (a b : Nat) : Nat := (a + b) % p
def sub (a b : Nat) : Nat := (a + p - b % p) % p
def mul (a b : Nat) : Nat := (a * b) % p

/-- `b ^ e mod m` by square-and-multiply over the bits of `e` (at most 256). -/
def powMod (b e m : Nat) : Nat := Id.run do
  let mut r := 1 % m
  let mut x := b % m
  for i in [0:256] do
    if (e >>> i) % 2 == 1 then r := (r * x) % m
    x := (x * x) % m
  return r

def inv (a : Nat) : Nat := powMod a (p - 2) p

def d : Nat := mul (p - 121665) (inv 121666)
def sqrtM1 : Nat := powMod 2 ((p - 1) / 4) p

/-- A point in extended coordinates `(X, Y, Z, T)` with `x = X/Z`, `y = Y/Z`, `xy = T/Z`. -/
structure Point where
  X : Nat
  Y : Nat
  Z : Nat
  T : Nat

def Point.neutral : Point := ⟨0, 1, 1, 0⟩

def padd (P Q : Point) : Point :=
  let A := mul (sub P.Y P.X) (sub Q.Y Q.X)
  let B := mul (add P.Y P.X) (add Q.Y Q.X)
  let C := mul (mul 2 (mul P.T Q.T)) d
  let D := mul 2 (mul P.Z Q.Z)
  let E := sub B A
  let F := sub D C
  let G := add D C
  let H := add B A
  ⟨mul E F, mul G H, mul F G, mul E H⟩

/-- `[s]P` by double-and-add over the bits of `s` (at most 256). -/
def smul (s : Nat) (P : Point) : Point := Id.run do
  let mut Q := Point.neutral
  let mut R := P
  for i in [0:256] do
    if (s >>> i) % 2 == 1 then Q := padd Q R
    R := padd R R
  return Q

def peq (P Q : Point) : Bool := mul P.X Q.Z == mul Q.X P.Z && mul P.Y Q.Z == mul Q.Y P.Z

/-- The `x` coordinate of the point with ordinate `y` and sign bit `sign`, or none. -/
def recoverX (y : Nat) (sign : Nat) : Option Nat :=
  if y ≥ p then none else
  let x2 := mul (sub (mul y y) 1) (inv (add (mul d (mul y y)) 1))
  if x2 == 0 then (if sign == 1 then none else some 0) else
  let x := powMod x2 ((p + 3) / 8) p
  let x := if mul x x == x2 then some x else if mul x x == sub 0 x2 then some (mul x sqrtM1) else none
  x.map fun x => if x % 2 != sign then p - x else x

def leNat (b : ByteArray) (off n : Nat) : Nat := Id.run do
  let mut r := 0
  for i in [0:n] do
    r := r + (b.get! (off + i)).toNat * 256 ^ i
  return r

def decode (b : ByteArray) (off : Nat) : Option Point := do
  let raw := leNat b off 32
  let y := raw % 2 ^ 255
  let sign := raw / 2 ^ 255
  let x ← recoverX y sign
  pure ⟨x, y, 1, mul x y⟩

def gy : Nat := mul 4 (inv 5)
def base : Point := match recoverX gy 0 with
  | some x => ⟨x, gy, 1, mul x gy⟩
  | none => Point.neutral

/-- RFC 8032 §5.1.7: verify `sig` (64 bytes) on `msg` under the public key `pk` (32 bytes). -/
@[gaimua_req "GM-PRM-002"]
def verify (pk msg sig : ByteArray) : Bool :=
  if pk.size != 32 || sig.size != 64 then false else
  match decode pk 0, decode sig 0 with
  | some A, some R =>
    let S := leNat sig 32 32
    if S ≥ L then false else
    let h := Sha512.hash ((sig.extract 0 32).append (pk.append msg))
    let k := leNat h 0 64 % L
    peq (smul S base) (padd R (smul k A))
  | _, _ => false

/-- A signature of the wrong length is never accepted, whatever the key and message. -/
@[gaimua_req "GM-PRM-002"]
theorem verify_length (pk msg sig : ByteArray) (h : sig.size ≠ 64) : verify pk msg sig = false := by
  simp [verify, h]

end GaiMua.Ed25519
