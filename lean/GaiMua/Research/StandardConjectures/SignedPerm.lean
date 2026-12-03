import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Maximal Galois group of Frobenius ⇒ genericity (M5, P5.6)

Let `P` be the normalized characteristic polynomial of Frobenius on `H²_prim` of a surface. It is reciprocal of
degree `2n`, with roots `α₁^{±1}, …, α_n^{±1}`. Its Galois group `G` acts on the roots by signed permutations,
`G ↪ W_{2n}`. Let `R ⊂ ℚⁿ` be the space of multiplicative relations modulo torsion: the rational span of the
`e ∈ ℤⁿ` with `∏ α_i^{e_i}` a root of unity. Then `R` is stable under `G`.

* `signed_invariant` — a subspace of `ℚⁿ`, `n ≥ 3`, stable under all permutations and all sign changes at two
  coordinates, is `0` or everything.
* `no_relation` — so if `G = W_{2n}` (or contains the even signed permutations, `W(D_n)`), and not every root is a root
  of unity, then `R = 0`. A ratio `α_i^{±1}/α_j^{±1}` (`i ≠ j`) or `α_i^{±2}` that is a root of unity would give a
  nonzero relation. Hence **no root is a root of unity and no ratio of two distinct roots is a root of unity**. This
  is the genericity hypothesis of the End-type world.
-/

namespace GaiMua.Research.StandardConjectures.SignedPerm

/-- Change the signs of the coordinates `i` and `j`. -/
def flip2 {n : ℕ} (i j : Fin n) (v : Fin n → ℚ) : Fin n → ℚ := fun k => if k = i ∨ k = j then -v k else v k

/-- **Invariant subspaces of the signed permutations.** -/
theorem signed_invariant {n : ℕ} (hn : 3 ≤ n) (V : Submodule ℚ (Fin n → ℚ))
    (hsign : ∀ i j, i ≠ j → ∀ v ∈ V, flip2 i j v ∈ V)
    (hperm : ∀ σ : Equiv.Perm (Fin n), ∀ v ∈ V, (v ∘ σ) ∈ V) : V = ⊥ ∨ V = ⊤ := by
  by_cases hV : V = ⊥
  · exact Or.inl hV
  · right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv0 (funext h)
    -- two further coordinates
    obtain ⟨j, hji⟩ : ∃ j : Fin n, j ≠ i := ⟨⟨if (i : ℕ) = 0 then 1 else 0, by split_ifs <;> omega⟩, by
      intro h; have := congrArg Fin.val h; simp at this; split_ifs at this <;> omega⟩
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
      by_contra h
      push_neg at h
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := fun k _ => by
        by_cases hk : k = i
        · simp [hk]
        · simp [h k hk]
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at this
      have := this.trans (Finset.card_le_two)
      omega
    -- w = v − flip₂(i,j) v is supported on {i, j}
    have hw : v - flip2 i j v ∈ V := V.sub_mem hv (hsign i j hji.symm v hv)
    have hw' : flip2 j k (v - flip2 i j v) ∈ V := hsign j k hkj.symm _ hw
    have hsum : (v - flip2 i j v) + flip2 j k (v - flip2 i j v) ∈ V := V.add_mem hw hw'
    have hei : Pi.single i (1 : ℚ) ∈ V := by
      have heq : (v - flip2 i j v) + flip2 j k (v - flip2 i j v) = (4 * v i) • Pi.single i (1 : ℚ) := by
        funext m
        simp only [flip2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hmi : m = i
        · subst hmi; simp [hji.symm, hki.symm]; ring
        · by_cases hmj : m = j
          · subst hmj; simp [hmi, hkj.symm]
          · by_cases hmk : m = k
            · subst hmk; simp [hmi, hmj]
            · simp [hmi, hmj, hmk]
      rw [heq] at hsum
      have h4 : (4 : ℚ) * v i ≠ 0 := mul_ne_zero (by norm_num) hi
      have := V.smul_mem (4 * v i)⁻¹ hsum
      rwa [smul_smul, inv_mul_cancel₀ h4, one_smul] at this
    have hall : ∀ m, Pi.single m (1 : ℚ) ∈ V := by
      intro m
      have := hperm (Equiv.swap i m) _ hei
      convert this using 1
      funext l
      simp only [Function.comp_apply, Pi.single_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    rw [eq_top_iff]
    intro x _
    rw [show x = ∑ m, x m • Pi.single m (1 : ℚ) by
      funext l; simp [Pi.single_apply]]
    exact V.sum_mem fun m _ => V.smul_mem _ (hall m)

/-- **No multiplicative relation.** -/
theorem no_relation {n : ℕ} (hn : 3 ≤ n) (R : Submodule ℚ (Fin n → ℚ))
    (hsign : ∀ i j, i ≠ j → ∀ v ∈ R, flip2 i j v ∈ R)
    (hperm : ∀ σ : Equiv.Perm (Fin n), ∀ v ∈ R, (v ∘ σ) ∈ R) (hnt : R ≠ ⊤) : ∀ e ∈ R, e = 0 := by
  rcases signed_invariant hn R hsign hperm with h | h
  · intro e he
    rw [h] at he
    exact (Submodule.mem_bot ℚ).mp he
  · exact absurd h hnt

end GaiMua.Research.StandardConjectures.SignedPerm
