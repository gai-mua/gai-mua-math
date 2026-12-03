-- the proof of the run of Section 3.6, as recorded in work/release/E4-SMOKE.json
example : ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), i) * 2 = n * (n + 1) := by
  have h₀ : ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), i) = n * (n + 1) / 2 := by
    intro n
    have h₁ : ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) / 2 := by
      have h₂ : ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) / 2 := by
        rw [Finset.sum_range_id]
        <;>
        simp [Nat.mul_succ, Nat.add_assoc]
        <;>
        ring_nf
        <;>
        omega
      exact h₂
    exact h₁
  intro n
  rw [h₀]
  have h₁ : n * (n + 1) / 2 * 2 = n * (n + 1) := by
    have h₂ : n * (n + 1) % 2 = 0 := by
      have h₃ : n * (n + 1) % 2 = 0 := by
        have h₄ : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases h₄ with (h₄ | h₄) <;> simp [h₄, Nat.mul_mod, Nat.add_mod, Nat.mod_mod, Nat.mod_eq_of_lt]
        <;> ring_nf at *
        <;> omega
      exact h₃
    have h₃ : n * (n + 1) / 2 * 2 = n * (n + 1) := by
      have h₄ : n * (n + 1) % 2 = 0 := h₂
      have h₅ : n * (n + 1) / 2 * 2 = n * (n + 1) := by
        have h₆ : n * (n + 1) = 2 * (n * (n + 1) / 2) := by
          omega
        omega
      exact h₅
    exact h₃
  omega
