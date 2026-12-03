module

public import GaiMua.Core.Math.Descent

/-!
# L7 in the discovery loop: the monodromy invariant of a holonomy obstruction (M4-10; M4-PLAN §1.3, G3)

A coherent descent datum that is not effective carries a certified obstruction of kind `holonomy`: a closed walk in
the nerve whose holonomy `h` is not `1` (`GaiMua.Descent.holonomy_obstructs`). Its generation space is
`trivialisingCover` and `monodromyInvariant` (`GaiMua.Discover.ObsKind.space`). This module proves what the second
action achieves: the `n`-th tensor power of the datum (`Datum.pow`, every comparison raised to the `n`-th power) has
holonomy `hⁿ` along every walk (`holonomy_pow`), so a holonomy of finite order `n` closes in the `n`-th power
(`pow_closes`). Whether the new datum is effective is decided by the kernel's `descent` judgment, whose global object
is checked (`effective_sound`).

The first example is the orientation sheaf of the circle, the local system of the two square roots of `t` around
`t = 0`: holonomy `−1`, order `2`; its square is trivial.
-/

@[expose] public section

namespace GaiMua.Descent

theorem rmul_pow (x y : Rat) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, rmul_pow x y n, Rat.mul_assoc, Rat.mul_assoc]
    congr 1
    rw [← Rat.mul_assoc, Rat.mul_comm (y ^ n) x, Rat.mul_assoc]

theorem rone_pow : ∀ n : Nat, (1 : Rat) ^ n = 1
  | 0 => by simp
  | n + 1 => by rw [Rat.pow_succ, rone_pow n, Rat.mul_one]

theorem rinv_pow (x : Rat) : ∀ n : Nat, x⁻¹ ^ n = (x ^ n)⁻¹
  | 0 => by simp; exact (Rat.inv_eq_of_mul_eq_one (Rat.mul_one 1)).symm
  | n + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ, rinv_pow x n, Rat.inv_mul_rev, Rat.mul_comm]

/-- The `n`-th tensor power of a datum: every comparison raised to the `n`-th power. -/
def Datum.pow (D : Datum) (n : Nat) : Datum :=
  { D with comparisons := D.comparisons.map fun c => { c with value := c.value ^ n } }

theorem lam_pow (D : Datum) (n a b : Nat) : (D.pow n).lam a b = (D.lam a b).map (· ^ n) := by
  simp only [Datum.lam, Datum.pow, List.find?_map, Function.comp_def]
  cases D.comparisons.find? (fun c => c.i == a && c.j == b) with
  | some c => simp
  | none =>
    cases D.comparisons.find? (fun c => c.i == b && c.j == a) with
    | none => simp
    | some c => simp [rinv_pow]

/-- **The holonomy of the tensor power** is the power of the holonomy, along every walk. -/
@[gaimua_req "GM-SIT-014"]
theorem holonomy_pow (D : Datum) (n : Nat) : ∀ w, holonomy (D.pow n) w = (holonomy D w).map (· ^ n)
  | a :: b :: rest => by
    have ih := holonomy_pow D n (b :: rest)
    simp only [holonomy, lam_pow, ih]
    cases D.lam a b <;> cases holonomy D (b :: rest) <;> simp [rmul_pow]
  | [_] => by simp [holonomy, rone_pow]
  | [] => by simp [holonomy, rone_pow]

/-- **The monodromy invariant closes the walk.** If the holonomy along a walk has order dividing `n`, the `n`-th
tensor power has holonomy `1` along it. -/
@[gaimua_req "GM-SIT-014"]
theorem pow_closes (D : Datum) (n : Nat) (w : List Nat) (h : Rat) (hh : holonomy D w = some h) (hn : h ^ n = 1) :
    holonomy (D.pow n) w = some 1 := by
  rw [holonomy_pow, hh]
  simp [hn]

/-- The order of a holonomy, the least `n ≤ bound` with `hⁿ = 1`, if there is one. -/
def order (h : Rat) (bound : Nat) : Option Nat :=
  ((List.range bound).find? fun k => h ^ (k + 1) == 1).map (· + 1)

theorem order_spec (h : Rat) (bound n : Nat) (hn : order h bound = some n) : h ^ n = 1 := by
  unfold order at hn
  cases hf : (List.range bound).find? (fun k => h ^ (k + 1) == 1) with
  | none => simp [hf] at hn
  | some k =>
    simp only [hf, Option.map_some, Option.some.injEq] at hn
    subst hn
    have := List.find?_some hf
    simpa using this

/-- The Möbius datum: three charts of the circle, comparisons `1, 1, −1`. -/
def mobius : Datum :=
  ⟨[0, 1, 2], [⟨0, 1, 1⟩, ⟨1, 2, 1⟩, ⟨2, 0, -1⟩], [], some "i-to-j", some "Property"⟩

/-- **Controls.** The Möbius datum is coherent and not effective (holonomy `−1` around the circle, order `2`); its
square is effective. -/
@[gaimua_req "GM-SIT-014"]
theorem mobius_controls :
    (match formation mobius with | .ok () => true | _ => false) = true ∧ coherence mobius = none ∧
    holonomy mobius [0, 1, 2, 0] = some (-1) ∧ order (-1) 12 = some 2 ∧
    holonomy (mobius.pow 2) [0, 1, 2, 0] = some 1 ∧
    (match effectivity mobius with | .notEffective _ _ => true | _ => false) = true ∧
    (match effectivity (mobius.pow 2) with | .effective _ => true | _ => false) = true := by
  decide +kernel

end GaiMua.Descent
