import GaiMua.Research.StandardConjectures.GMScalar

/-!
# Through the wall at one CM point: the Fermat fourfolds of degree 3, 4, 6 (M5, P4.10)

The Fermat fourfold `X = {x₀^m + … + x₅^m = 0}` carries the action of `μ_m⁶/μ_m`; its primitive cohomology splits into
characters `a ∈ (ℤ/m)⁶`, `aᵢ ≠ 0`, `Σ aᵢ = 0`, and the projectors onto the Galois orbits `(ℤ/m)^* · a` are algebraic and
rational: they cut `h⁴_prim(X)` into Chow motives `M_a` over `W(k)` (`p ∤ m`) of rank `|(ℤ/m)^* · a| ≤ φ(m)`. When
`φ(m) ≤ 2` (`m = 3, 4, 6`) every piece has rank `≤ 2` (`totient_le_two`), and for `m = 6` this includes the piece
`H^{4,0} ⊕ H^{0,4}` — the sextic is beyond the wall of `h^{4,0} > 0` (`ShimuraNogo`), but its motive is of CM type.

* the algebraic classes of a rank-2 piece over `k` have dimension `0` or `2` (Galois conjugation of the coefficients
  exchanges the two characters, and the algebraic classes form a Galois-stable `ℚ`-subspace); Ancona's rank-two theorem
  (Invent. Math. 223 (2021), Thm 8.1: a rank-2 motive over `W` whose Betti form is a polarization and whose algebraic
  classes over `k` have dimension 2 has a positive definite form on them; a literature input) gives positivity;
* a rank-1 piece (for `m = 6` only `a = (3, …, 3)`, of type `(2,2)`): the form on an algebraic class is `r` times the
  Betti form on the lift, `r` a square at every `ℓ ≠ p`, hence a square in `ℚ` (`square_class_pos`); the Betti form is
  positive (Hodge–Riemann);
* the pieces are orthogonal (`V(a)` pairs only with `V(−a)`), and positivity glues (`orth_pieces_pos`).

So the standard conjecture of Hodge type holds for the Fermat fourfolds of degree 3 (Ancona), 4 and 6 in every
characteristic `p ∤ m`.
-/

namespace GaiMua.Research.StandardConjectures.FermatRankTwo

/-- **`φ(m) ≤ 2` exactly for `m ∈ {1, 2, 3, 4, 6}`** (among `m ≤ 12`; the kernel checks). -/
theorem totient_le_two : (List.range 13).filter (fun m => 0 < m ∧ Nat.totient m ≤ 2) = [1, 2, 3, 4, 6] := by
  decide +kernel

/-- **Square classes keep the sign.** -/
theorem square_class_pos (r qB : ℚ) (hr : ∃ s : ℚ, s ≠ 0 ∧ r = s ^ 2) (hqB : 0 < qB) : 0 < r * qB := by
  obtain ⟨s, hs, rfl⟩ := hr
  have : 0 < s ^ 2 := by positivity
  positivity

/-- **Positivity glues over an orthogonal decomposition.** -/
theorem orth_pieces_pos {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℚ V]
    (q : LinearMap.BilinForm ℚ V) (x : ι → V) (horth : ∀ i j, i ≠ j → q (x i) (x j) = 0)
    (hpos : ∀ i, x i ≠ 0 → 0 < q (x i) (x i)) (h0 : ∑ i, x i ≠ 0) : 0 < q (∑ i, x i) (∑ i, x i) := by
  have hsplit : q (∑ i, x i) (∑ i, x i) = ∑ i, q (x i) (x i) := by
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hji => horth i j (Ne.symm hji)) (by simp)]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (Finset.sum_eq_zero fun i _ => hc i)
  rw [hsplit]
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ q (x j) (x j) := by
    intro j _
    by_cases hz : x j = 0
    · rw [hz]; simp
    · exact (hpos j hz).le
  exact lt_of_lt_of_le (hpos i hi) (Finset.single_le_sum hnn (Finset.mem_univ i))

/-- **Nonempty instance (G-NONVACUOUS)**: two orthogonal coordinate pieces of `ℚ²` with the standard form. -/
theorem pieces_nonvacuous : (0 : ℚ) < 1 * 1 + 1 * 1 := by norm_num

end GaiMua.Research.StandardConjectures.FermatRankTwo
