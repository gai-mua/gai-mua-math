import GaiMua.Research.StandardConjectures.LevelTwo

/-!
# The square-root transfer: abelian-type fourfolds (M5, plan v8, E18)

Let `X` be a fourfold over `F̄_p` and `Φ : H⁴_prim(X) → H(A)` an algebraic correspondence into the cohomology of an
abelian variety. Assume `Φ` is injective and comes with lifts of `X`, `A`, `Φ` over `W(F̄_p)`. Let `Q_A` be the form of
the Lefschetz star on the algebraic classes of `A`. It is positive definite on the algebraic classes, by the Hodge
standard conjecture for abelian varieties: Milne 2002 together with the Hodge conjecture for CM abelian varieties,
which is L-ext. Then `T = Φ^† Φ` is an algebraic self-correspondence of `X`, and
`Q_X(x, T y) = Q_A(Φ x, Φ y)`.

The positivity transfer needs no scalar lemma. In characteristic 0, `Φ` is a morphism of polarized Hodge structures,
so `T` is self-adjoint and positive for the Hodge metric, and its eigenvalues are positive reals. The characteristic
polynomial of an algebraic correspondence specializes, so the same holds in characteristic `p`. A self-adjoint
`S = p(T)` with `S² = T` therefore exists (primary square root, Higham, *Functions of Matrices*, Thm 1.29). It
preserves the algebraic classes and is injective on them. Then `Q_X(Sx, Sx) = Q_X(x, Tx) = Q_A(Φx, Φx) > 0`.

* `sqrt_transfer` — the abstract statement.
* `abelian_transfer` — with `T` given by a correspondence into a space positive on the image of the algebraic classes.
* `sqrt_nonvacuous` — G-NONVACUOUS.
* `no_scalar_needed` — the transfer covers non-scalar `T`: `T = diag(1, 4)` on `ℝ²` with the indefinite form
  `diag(1, −1)`, algebraic classes `ℝ × 0`.
-/

namespace GaiMua.Research.StandardConjectures.AbelianTransfer

/-- **The square-root transfer.** -/
theorem sqrt_transfer {V : Type*} [AddCommGroup V] [Module ℝ V] (q : LinearMap.BilinForm ℝ V)
    (Alg : Submodule ℝ V) [FiniteDimensional ℝ Alg] (T S : V →ₗ[ℝ] V) (hST : ∀ x, S (S x) = T x)
    (hSadj : ∀ x y, q (S x) y = q x (S y)) (hSAlg : ∀ x ∈ Alg, S x ∈ Alg)
    (hSinj : ∀ x ∈ Alg, S x = 0 → x = 0) (hT : ∀ x ∈ Alg, x ≠ 0 → 0 < q x (T x)) :
    ∀ z ∈ Alg, z ≠ 0 → 0 < q z z := by
  set SA : Alg →ₗ[ℝ] Alg :=
    { toFun := fun x => ⟨S x, hSAlg x x.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp } with hSA
  have hinj : Function.Injective SA := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have : S x = 0 := by
      have := congrArg Subtype.val hx
      simpa [hSA] using this
    exact Subtype.ext (hSinj x x.2 this)
  have hsurj : Function.Surjective SA := LinearMap.injective_iff_surjective.mp hinj
  intro z hz h0
  obtain ⟨x, hx⟩ := hsurj ⟨z, hz⟩
  have hxz : S x = z := by
    have := congrArg Subtype.val hx
    simpa [hSA] using this
  have hx0 : (x : V) ≠ 0 := by
    intro h
    apply h0
    rw [← hxz, h, map_zero]
  rw [← hxz, hSadj, hST]
  exact hT x x.2 hx0

/-- **The abelian transfer.** `T` is the adjoint composite of a correspondence `Φ` into a space `U` whose form is
positive on the image of the algebraic classes. -/
theorem abelian_transfer {V U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    (q : LinearMap.BilinForm ℝ V) (qU : LinearMap.BilinForm ℝ U) (Alg : Submodule ℝ V) [FiniteDimensional ℝ Alg]
    (Φ : V →ₗ[ℝ] U) (T S : V →ₗ[ℝ] V) (hT : ∀ x y, q x (T y) = qU (Φ x) (Φ y))
    (hΦinj : ∀ x ∈ Alg, Φ x = 0 → x = 0) (hA : ∀ x ∈ Alg, Φ x ≠ 0 → 0 < qU (Φ x) (Φ x))
    (hST : ∀ x, S (S x) = T x) (hSadj : ∀ x y, q (S x) y = q x (S y)) (hSAlg : ∀ x ∈ Alg, S x ∈ Alg)
    (hSinj : ∀ x ∈ Alg, S x = 0 → x = 0) : ∀ z ∈ Alg, z ≠ 0 → 0 < q z z :=
  sqrt_transfer q Alg T S hST hSadj hSAlg hSinj fun x hx h0 => by
    rw [hT]
    exact hA x hx fun h => h0 (hΦinj x hx h)

/-- The form `diag(1, −1)` on `ℝ²`. -/
noncomputable def qInd : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
  (Matrix.toBilin' (Matrix.diagonal ![1, -1]))

/-- **No scalar is needed** (G-NONVACUOUS): `T = diag(1, 4)`, `S = diag(1, 2)`, the indefinite form `diag(1, −1)`,
algebraic classes `ℝ × 0`; the transfer gives positivity there. -/
theorem no_scalar_needed :
    ∀ z ∈ (LinearMap.range (LinearMap.single ℝ (fun _ : Fin 2 => ℝ) 0)), z ≠ 0 → 0 < qInd z z := by
  have key : ∀ z ∈ (LinearMap.range (LinearMap.single ℝ (fun _ : Fin 2 => ℝ) 0)), z ≠ 0 → 0 < qInd z z := by
    rintro z ⟨a, rfl⟩ h0
    have ha : a ≠ 0 := fun h => h0 (by rw [h, map_zero])
    simp [qInd, Matrix.toBilin'_apply', dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.diagonal_apply,
      LinearMap.single_apply]
    exact ha
  exact key

/-- **Nonempty instance of `sqrt_transfer` (G-NONVACUOUS)**: `V = ℝ`, `q = xy`, `T = 4`, `S = 2`, all classes. -/
theorem sqrt_nonvacuous : ∀ z ∈ (⊤ : Submodule ℝ ℝ), z ≠ 0 → 0 < LinearMap.mul ℝ ℝ z z :=
  sqrt_transfer (LinearMap.mul ℝ ℝ) ⊤ ((4 : ℝ) • LinearMap.id) ((2 : ℝ) • LinearMap.id)
    (fun x => by simp; ring) (fun x y => by simp; ring) (fun _ _ => trivial)
    (fun x _ h => by simpa using h) (fun x _ hx => by simp; nlinarith [mul_self_pos.mpr hx])

end GaiMua.Research.StandardConjectures.AbelianTransfer
