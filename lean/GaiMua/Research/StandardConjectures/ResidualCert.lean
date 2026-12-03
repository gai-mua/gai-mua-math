import GaiMua.Research.StandardConjectures.UnitaryModel
import GaiMua.Core.Attack.Pratt

/-!
# Residual certificates (M5, plan v6.2 S1.3; layer L5)

A residual certificate says why a block of Tate classes is not closed by the known experts. Each axis has a
checkable witness and a soundness theorem that states exactly what the witness excludes.

* **Multiplicity axis** (`Derog`): the Frobenius `π` on the piece satisfies a monic polynomial of degree `m < n`.
  `derog_no_cyclic` — then no vector is cyclic, so the End-type expert (`EndTypeAlg.endtype_alg_pos`, hypothesis
  `hcyc`) does not apply at any step `π^k` with `m < n`.
* **Intrinsic axis** (`FrobBlind`): `π B = B` for the block `B`. `frobBlind_pow` — every power of `π` fixes it, so
  traces of all powers are the dimension, and purity holds for `q` and `−q` alike (`EndDescent.nogo_intrinsic`).
* **Local axis**: a pair accepted by `Attack.checkLocalInvariantCert` (certified primes, D61 K2–K3);
  `localInvariantCert_sound` — equal local data at certified primes, different signatures.
* **Core** (`Cert`): the local axis together with the multiplicity or the intrinsic axis.
  `residual_sound` collects the three conclusions.
-/

namespace GaiMua.Research.StandardConjectures.ResidualCert

open Matrix

/-- **Multiplicity axis.** A monic annihilating polynomial of degree `m < n`. -/
structure Derog {n : ℕ} (π : Matrix (Fin n) (Fin n) ℚ) where
  m : ℕ
  hm : m < n
  c : Fin m → ℚ
  hann : π ^ m + ∑ i, c i • π ^ (i : ℕ) = 0

theorem pow_mem_span {n : ℕ} (π : Matrix (Fin n) (Fin n) ℚ) (D : Derog π) (v : Fin n → ℚ) :
    ∀ k, (π ^ k) *ᵥ v ∈ Submodule.span ℚ (Set.range fun i : Fin D.m => (π ^ (i : ℕ)) *ᵥ v) := by
  set W := Submodule.span ℚ (Set.range fun i : Fin D.m => (π ^ (i : ℕ)) *ᵥ v) with hW
  -- W is stable under π
  have hstab : ∀ y ∈ W, π *ᵥ y ∈ W := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      by_cases hi : (i : ℕ) + 1 < D.m
      · exact Submodule.subset_span ⟨⟨(i : ℕ) + 1, hi⟩, rfl⟩
      · have hi' : (i : ℕ) + 1 = D.m := by omega
        rw [hi']
        have hrel : (π ^ D.m) *ᵥ v = -∑ j, D.c j • ((π ^ (j : ℕ)) *ᵥ v) := by
          have h := congrArg (fun M => M *ᵥ v) D.hann
          simp only [Matrix.add_mulVec, Matrix.zero_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec] at h
          rw [eq_neg_iff_add_eq_zero]
          exact h
        rw [hrel]
        exact W.neg_mem (W.sum_mem fun j _ => W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact W.add_mem hx hy
    | smul a x _ hx => rw [Matrix.mulVec_smul]; exact W.smul_mem a hx
  intro k
  induction k with
  | zero =>
    by_cases h0 : 0 < D.m
    · have hmem : (π ^ ((⟨0, h0⟩ : Fin D.m) : ℕ)) *ᵥ v ∈ W :=
        Submodule.subset_span (Set.mem_range_self (⟨0, h0⟩ : Fin D.m))
      simpa using hmem
    · -- m = 0: π^0 = −0, so the identity is 0
      have hm0 : D.m = 0 := by omega
      have h := D.hann
      have hsum : ∑ i : Fin D.m, D.c i • π ^ (i : ℕ) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact absurd i.isLt (by omega)
      rw [hsum, add_zero, hm0, pow_zero] at h
      rw [pow_zero, h, Matrix.zero_mulVec]
      exact W.zero_mem
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact hstab _ ih

/-- **No cyclic vector.** -/
theorem derog_no_cyclic {n : ℕ} (π : Matrix (Fin n) (Fin n) ℚ) (D : Derog π) (v : Fin n → ℚ) :
    Submodule.span ℚ (Set.range fun i : Fin n => (π ^ (i : ℕ)) *ᵥ v) ≠ ⊤ := by
  intro htop
  have hle : Submodule.span ℚ (Set.range fun i : Fin n => (π ^ (i : ℕ)) *ᵥ v) ≤
      Submodule.span ℚ (Set.range fun i : Fin D.m => (π ^ (i : ℕ)) *ᵥ v) :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact pow_mem_span π D v i)
  rw [htop] at hle
  have h1 := Submodule.finrank_mono hle
  rw [finrank_top, Module.finrank_fin_fun] at h1
  have h2 := finrank_range_le_card (R := ℚ) (fun i : Fin D.m => (π ^ (i : ℕ)) *ᵥ v)
  rw [Fintype.card_fin] at h2
  have h2' : Module.finrank ℚ (Submodule.span ℚ (Set.range fun i : Fin D.m => (π ^ (i : ℕ)) *ᵥ v)) ≤ D.m := h2
  have := D.hm
  omega

/-- **Intrinsic axis.** The block `B` is fixed by `π`. -/
def FrobBlind {n b : ℕ} (π : Matrix (Fin n) (Fin n) ℚ) (B : Matrix (Fin n) (Fin b) ℚ) : Prop := π * B = B

theorem frobBlind_pow {n b : ℕ} (π : Matrix (Fin n) (Fin n) ℚ) (B : Matrix (Fin n) (Fin b) ℚ)
    (h : FrobBlind π B) : ∀ k : ℕ, π ^ k * B = B := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Matrix.mul_assoc, ih, h]

/-- **A residual certificate of the core.** -/
structure Cert {n b : ℕ} (π : Matrix (Fin n) (Fin n) ℚ) (B : Matrix (Fin n) (Fin b) ℚ) where
  f : List Int
  g : List Int
  primes : List Nat
  cert : List (Nat × Nat × List (Nat × Nat))
  hlocal : GaiMua.Attack.checkLocalInvariantCert f g primes cert = true
  frob : Nonempty (Derog π) ∨ FrobBlind π B

/-- **Soundness of the residual certificate.** -/
theorem residual_sound {n b : ℕ} (π : Matrix (Fin n) (Fin n) ℚ) (B : Matrix (Fin n) (Fin b) ℚ)
    (R : Cert π B) :
    ((∀ p ∈ R.primes, p.Prime) ∧ R.f.length = R.g.length ∧
        (∀ p ∈ R.primes, GaiMua.Attack.localAt R.f p = GaiMua.Attack.localAt R.g p) ∧
        GaiMua.Attack.signs R.f ≠ GaiMua.Attack.signs R.g) ∧
      ((∀ v : Fin n → ℚ, Submodule.span ℚ (Set.range fun i : Fin n => (π ^ (i : ℕ)) *ᵥ v) ≠ ⊤) ∨
        ∀ k : ℕ, π ^ k * B = B) := by
  refine ⟨GaiMua.Attack.localInvariantCert_sound _ _ _ _ R.hlocal, ?_⟩
  rcases R.frob with hD | h
  · obtain ⟨D⟩ := hD
    exact Or.inl fun v => derog_no_cyclic π D v
  · exact Or.inr (frobBlind_pow π B h)

/-! ## Controls -/

/-- `π = 1` on `ℚ²` is derogatory (`π − 1 = 0`, degree `1 < 2`). -/
def derogOne : Derog (1 : Matrix (Fin 2) (Fin 2) ℚ) where
  m := 1
  hm := by norm_num
  c := fun _ => -1
  hann := by simp

/-- **The core certificate of the Tate line** (G-NONVACUOUS): `π = 1` on `ℚ²`, the block of both coordinates, and the
local pair `⟨1, 1⟩`, `⟨−1, −1⟩` at the certified primes `3, 7`. -/
def coreExample : Cert (1 : Matrix (Fin 2) (Fin 2) ℚ) (1 : Matrix (Fin 2) (Fin 2) ℚ) where
  f := [1, 1]
  g := [-1, -1]
  primes := [3, 7]
  cert := [(2, 1, []), (3, 2, [(2, 1)]), (7, 3, [(2, 1), (3, 1)])]
  hlocal := GaiMua.Attack.localInvariantCert_positive
  frob := Or.inl ⟨derogOne⟩

theorem core_nonvacuous :
    (∀ v : Fin 2 → ℚ, Submodule.span ℚ (Set.range fun i : Fin 2 => ((1 : Matrix (Fin 2) (Fin 2) ℚ) ^ (i : ℕ)) *ᵥ v)
      ≠ ⊤) := by
  have := (residual_sound _ _ coreExample).2
  rcases this with h | h
  · exact h
  · exact fun v => derog_no_cyclic _ derogOne v

end GaiMua.Research.StandardConjectures.ResidualCert
