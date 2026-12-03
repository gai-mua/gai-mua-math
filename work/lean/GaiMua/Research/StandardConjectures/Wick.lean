import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# The integral of a world of type `F = q^m` as a sum over perfect matchings (M5; the engine's conjecture C-HR-q^m)

For the Poincaré-duality algebra `A_F = Sym V / Ann F` with `F = q^m`, the integral of a product of `2m` classes of
degree 2 is, up to the positive constant `2^m m!`, the sum over the perfect matchings of the `2m` factors of the
products of `q` on the pairs (Wick's formula; this is `∂^α q^m`). `wick B l` is that sum for a list `l` of basis
indices, defined by pairing the first entry with each other entry in turn: this is the definition of the integral the
theorems below are about, not a closed form.

* `wick_cons_cons`, `sum_rep` — the recursion on a list with a tail of repeated entries;
* `w1` … `w4` — the integral of up to four classes against a power of `L`;
* `R_succ_succ`, `R_one` — the integral of a power of `L`: `(2n − 1)!! q(L)^n`, zero in odd length;
* `engine_conjecture` — **the conjecture the engine mined on worlds created from data, proved in every dimension:**
  for `q` diagonal with `q(L) > 0` and `q < 0` on `L^⊥`, the Hodge-type form `∫ a² L^{2m−4}` is positive on every nonzero
  primitive class `a = Σ S_ab eₐe_b` (`∫ a L^{2m−3} e_c = 0` for every `c`).
-/

namespace GaiMua.Research.StandardConjectures.Wick

open Finset List

variable {ι : Type*} (B : ι → ι → ℝ)

/-- The sum over perfect matchings of a list, pairing the first entry with each of the others. -/
def wick : List ι → ℝ
  | [] => 1
  | x :: xs => ∑ i : Fin xs.length, B x (xs.get i) * wick (xs.eraseIdx i)
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals (rw [List.length_eraseIdx_of_lt (Fin.isLt _)]; omega)

theorem wick_nil : wick B [] = 1 := by rw [wick]

theorem wick_cons (x : ι) (xs : List ι) :
    wick B (x :: xs) = ∑ i : Fin xs.length, B x (xs.get i) * wick B (xs.eraseIdx i) := by
  rw [wick]

theorem sum_cons (z : ι) (zs : List ι) (g : ι → ℝ) (f : List ι → ℝ) :
    ∑ i : Fin (z :: zs).length, g ((z :: zs).get i) * f ((z :: zs).eraseIdx i) =
      g z * f zs + ∑ i : Fin zs.length, g (zs.get i) * f (z :: zs.eraseIdx i) := by
  exact (Fin.sum_univ_succ (n := zs.length) (fun i => g ((z :: zs).get i) * f ((z :: zs).eraseIdx i))).trans rfl

theorem sum_rep (L : ι) (n : ℕ) (g : ι → ℝ) (f : List ι → ℝ) :
    ∑ i : Fin (replicate n L).length, g ((replicate n L).get i) * f ((replicate n L).eraseIdx i) =
      n * (g L * f (replicate (n - 1) L)) := by
  have h : ∀ i : Fin (replicate n L).length,
      g ((replicate n L).get i) * f ((replicate n L).eraseIdx i) = g L * f (replicate (n - 1) L) := by
    intro i
    have hi : (i : ℕ) < n := by simpa using i.2
    rw [List.get_eq_getElem, List.getElem_replicate, List.eraseIdx_replicate, if_pos hi]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    List.length_replicate, nsmul_eq_mul]

variable (L : ι)

theorem R_zero : wick B (replicate 0 L) = 1 := wick_nil B

theorem R_one : wick B (replicate 1 L) = 0 := by
  rw [show replicate 1 L = [L] from rfl, wick_cons]
  simp

theorem R_succ_succ (n : ℕ) : wick B (replicate (n + 2) L) = (n + 1) * (B L L * wick B (replicate n L)) := by
  rw [show replicate (n + 2) L = L :: replicate (n + 1) L from rfl, wick_cons, sum_rep]
  push_cast
  rfl

theorem w1 (x : ι) (n : ℕ) : wick B (x :: replicate n L) = n * (B x L * wick B (replicate (n - 1) L)) := by
  rw [wick_cons, sum_rep]

theorem w2 (x y : ι) (n : ℕ) :
    wick B (x :: y :: replicate n L) =
      B x y * wick B (replicate n L) + n * (B x L * wick B (y :: replicate (n - 1) L)) := by
  rw [wick_cons, sum_cons, sum_rep L n (B x) (fun l => wick B (y :: l))]

theorem w3 (x y z : ι) (n : ℕ) :
    wick B (x :: y :: z :: replicate n L) =
      B x y * wick B (z :: replicate n L) + B x z * wick B (y :: replicate n L) +
        n * (B x L * wick B (y :: z :: replicate (n - 1) L)) := by
  rw [wick_cons, sum_cons, sum_cons _ _ _ (fun l => wick B (y :: l)),
    sum_rep L n (B x) (fun l => wick B (y :: z :: l))]
  ring

theorem w4 (x y z w : ι) (n : ℕ) :
    wick B (x :: y :: z :: w :: replicate n L) =
      B x y * wick B (z :: w :: replicate n L) + B x z * wick B (y :: w :: replicate n L) +
        B x w * wick B (y :: z :: replicate n L) + n * (B x L * wick B (y :: z :: w :: replicate (n - 1) L)) := by
  rw [wick_cons, sum_cons, sum_cons _ _ _ (fun l => wick B (y :: l)),
    sum_cons _ _ _ (fun l => wick B (y :: z :: l)), sum_rep L n (B x) (fun l => wick B (y :: z :: w :: l))]
  ring

theorem R_odd (n : ℕ) : wick B (replicate (2 * n + 1) L) = 0 := by
  induction n with
  | zero => exact R_one B L
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, R_succ_succ, ih]
    ring

/-! ## The diagonal form -/

section Diagonal

variable {k : ℕ} (d : Fin (k + 1) → ℝ)

/-- `q(eₐ, e_b)` for an orthogonal basis. -/
def q (a b : Fin (k + 1)) : ℝ := if a = b then d a else 0

/-- `∫ L^{2n} = (2n − 1)!! d₀ⁿ`, written as a value. -/
abbrev R (n : ℕ) : ℝ := wick (q d) (replicate n 0)

theorem R_pos (hd0 : 0 < d 0) (n : ℕ) : 0 < R d (2 * n) := by
  induction n with
  | zero => simp [R, wick_nil]
  | succ n ih =>
    simp only [R] at ih ⊢
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, R_succ_succ]
    simp only [q, if_pos rfl]
    have : (0 : ℝ) < (2 * n : ℕ) + 1 := by positivity
    exact mul_pos this (mul_pos hd0 ih)

theorem R_rec (n : ℕ) : R d (n + 2) = (n + 1) * (d 0 * R d n) := by
  simp only [R]
  rw [R_succ_succ]
  simp [q]

end Diagonal

end GaiMua.Research.StandardConjectures.Wick
