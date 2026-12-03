module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import GaiMua.Core.Method.Library

/-!
# The amplification family (tensor power trick)

A quantity `a` and a comparison `b` both multiply under an amplifier (`amp n = aⁿ`, `cmp n = bⁿ`: the n-th tensor
power, the n-th extension of the base field, the n-th strong power of a graph), and one bound holds at every power
with a constant `C` that does not depend on `n`. Then `a ≤ b`: the constant disappears in the limit, because
`(a/b)ⁿ ≤ C` for all `n` forces `a/b ≤ 1`.

* `sound`: the soundness metatheorem (`[GM-MCL-001]`).
* `all_necessary`: each role cannot be dropped (`[GM-MCL-007]`): without multiplicativity of the quantity, of the
  comparison, or the uniform bound, an instance with the other certificates satisfied has `a > b`.
-/

@[expose] public section

namespace GaiMua.Method.Amplify

/-- An instance: the quantity, the comparison, the constant and their values on the powers of the amplifier. -/
structure Inst where
  a : ℝ
  b : ℝ
  C : ℝ
  amp : ℕ → ℝ
  cmp : ℕ → ℝ

/-- The core of the method: a uniform bound on all powers removes the constant. -/
theorem core (a b C : ℝ) (hb : 0 ≤ b) (h : ∀ n : ℕ, 1 ≤ n → a ^ n ≤ C * b ^ n) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · have h1 := h 1 le_rfl
    rw [← hb0] at h1
    simp only [pow_one, mul_zero] at h1
    linarith
  · have hr : 1 < a / b := (one_lt_div hbpos).2 hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hr
    have h1 := h (n + 1) (by omega)
    have hC : (a / b) ^ (n + 1) ≤ C := by
      rw [div_pow, div_le_iff₀ (pow_pos hbpos _)]
      exact h1
    have hmono : (a / b) ^ n ≤ (a / b) ^ (n + 1) := pow_le_pow_right₀ hr.le (by omega)
    linarith

/-- Role 0: the quantity is multiplicative under the amplifier. -/
def c0 (i : Inst) : Prop := (∀ n, i.amp n = i.a ^ n) ∧ 0 ≤ i.a
/-- Role 1: the comparison is multiplicative under the amplifier. -/
def c1 (i : Inst) : Prop := (∀ n, i.cmp n = i.b ^ n) ∧ 0 ≤ i.b
/-- Role 2: one bound at every power, with one constant. -/
def c2 (i : Inst) : Prop := ∀ n : ℕ, 1 ≤ n → i.amp n ≤ i.C * i.cmp n

/-- The amplification skeleton. -/
def skeleton : Skeleton Inst where
  decl := Library.amplify
  certs i := [c0 i, c1 i, c2 i]
  certs_length _ := rfl
  concl i := i.a ≤ i.b
  sound i h := by
    obtain ⟨⟨hq, _⟩, ⟨hc, hb⟩, h2⟩ := certified3.1 h
    exact core i.a i.b i.C hb fun n hn => by simpa [hq n, hc n] using h2 n hn

/-- **Soundness of the amplification method.** Multiplicative quantity, multiplicative comparison and one uniform
bound give `a ≤ b`. -/
@[gaimua_req "GM-MCL-001"]
theorem sound (i : Inst) (h : skeleton.Certified i) : i.a ≤ i.b := skeleton.apply i h

/-- **Every role of the amplification method is necessary.** Role 0 dropped: `amp ≡ 0` while `a = 2 > 1 = b`;
role 1 dropped: `cmp ≡ 1` while `b = 0 < 1 = a`; role 2 dropped: `a = 2`, `b = 1`, both multiplicative. -/
@[gaimua_req "GM-MCL-007"]
theorem all_necessary : AllNecessary skeleton := by
  intro r
  match r with
  | ⟨0, _⟩ =>
    refine ⟨⟨2, 1, 1, fun _ => 0, fun _ => 1⟩, fun r' hr => ?_, fun h => by norm_num [skeleton] at h⟩
    match r' with
    | ⟨0, _⟩ => exact absurd rfl hr
    | ⟨1, _⟩ => exact show c1 _ from ⟨fun n => (one_pow n).symm, zero_le_one⟩
    | ⟨2, _⟩ => exact show c2 _ from fun _ _ => by norm_num
  | ⟨1, _⟩ =>
    refine ⟨⟨1, 0, 1, fun _ => 1, fun _ => 1⟩, fun r' hr => ?_, fun h => by norm_num [skeleton] at h⟩
    match r' with
    | ⟨0, _⟩ => exact show c0 _ from ⟨fun n => (one_pow n).symm, zero_le_one⟩
    | ⟨1, _⟩ => exact absurd rfl hr
    | ⟨2, _⟩ => exact show c2 _ from fun _ _ => by norm_num
  | ⟨2, _⟩ =>
    refine ⟨⟨2, 1, 0, fun n => 2 ^ n, fun n => 1 ^ n⟩, fun r' hr => ?_, fun h => by norm_num [skeleton] at h⟩
    match r' with
    | ⟨0, _⟩ => exact show c0 _ from ⟨fun _ => rfl, by norm_num⟩
    | ⟨1, _⟩ => exact show c1 _ from ⟨fun _ => rfl, zero_le_one⟩
    | ⟨2, _⟩ => exact absurd rfl hr

end GaiMua.Method.Amplify
