module

public import GaiMua.Core.Kernel.LinAlg
public import GaiMua.Core.Math.Finite

/-!
# Chapter 31: L4, the descent solve, exactly over ℚ

The descent system reads the restrictions of the embedding the attention layer reads (`[GM-TOP-056]`): it is given
the coboundary `δ` of that embedding and nothing else, and a system that carries restriction parameters of its own is
refused (`F-NUC-GEOMETRY-DUPLICATED`). The gluing operator `Glue_τ = (I + τ L)⁻¹`, `L = δᵀ δ`, is applied in
factorised form: the engine solves `x + τ δᵀ (δ x) = b` by exact elimination and the check here recomputes the left
side without forming `L`.

`glue_minimises` is the theorem the layer rests on: a checked solution minimises `‖y − b‖² + τ ‖δ y‖²` over every
`y`, and the excess of any other `y` is exactly `‖y − x‖² + τ ‖δ (y − x)‖²`. At `τ = 0` the operator is the identity
(`glue_zero`), and the step size reaches zero exactly through the hard gate (`[GM-TOP-058]`). A refinement candidate is
admitted only when it contributes on the essential subspace (`[GM-TOP-066]`); `inert_sound` is the statement that a
refused candidate vanishes on the whole image of `δᵀ`, the orthogonal complement of the global sections.
-/

@[expose] public section

namespace GaiMua.Glue

open LinAlg Finite

/-! ## Lemmas -/

theorem normSq_two : ∀ u v : Vec, u.length = v.length →
    normSq u = normSq (vsub u v) + 2 * dot (vsub u v) v + normSq v
  | a :: u, b :: v, h => by
    simp only [normSq, vsub, List.zipWith_cons_cons, dot]
    have := normSq_two u v (by simpa using h)
    simp only [normSq, vsub] at this
    rw [this]; grind
  | [], [], _ => by simp only [normSq, vsub, List.zipWith, dot]; grind
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem normSq_three : ∀ u v w : Vec, u.length = w.length → v.length = w.length →
    normSq (vsub u w) = normSq (vsub u v) + 2 * dot (vsub u v) (vsub v w) + normSq (vsub v w)
  | a :: u, b :: v, c :: w, h1, h2 => by
    simp only [normSq, vsub, List.zipWith_cons_cons, dot]
    have := normSq_three u v w (by simpa using h1) (by simpa using h2)
    simp only [normSq, vsub] at this
    rw [this]; grind
  | [], [], [], _, _ => by simp only [normSq, vsub, List.zipWith, dot]; grind
  | [], _ :: _, _, _, h2 => by simp at h2; cases ‹List Rat› <;> simp_all
  | _ :: _, [], _, h1, h2 => by simp at h1 h2; omega
  | _ :: _, _ :: _, [], h1, _ => by simp at h1
  | [], [], _ :: _, h1, _ => by simp at h1

theorem dot_vsub_right (r y x : Vec) (hy : y.length = r.length) (hx : x.length = r.length) :
    dot r (vsub y x) = dot r y - dot r x := by
  rw [dot_comm, dot_vsub_left y x r hy hx, dot_comm y, dot_comm x]

theorem mulVec_vsub (A : Mat) (y x : Vec) (hr : ∀ r ∈ A, r.length = y.length) (hx : x.length = y.length) :
    mulVec A (vsub y x) = vsub (mulVec A y) (mulVec A x) := by
  induction A with
  | nil => simp [mulVec, vsub]
  | cons r A ih =>
    have hr0 := hr r (by simp)
    have hA := ih (fun r' h => hr r' (by simp [h]))
    simp only [mulVec, List.map_cons] at hA ⊢
    rw [dot_vsub_right r y x (by rw [hr0]) (by rw [hx, hr0]), hA]
    simp only [vsub, List.zipWith_cons_cons]

theorem cancel : ∀ (d x g : Vec) (τ : Rat), d.length = x.length → g.length = x.length →
    dot d (vsub x (vadd x (smul τ g))) = -(τ * dot d g)
  | e :: d, a :: x, c :: g, τ, h1, h2 => by
    simp only [vsub, vadd, smul, List.map_cons, List.zipWith_cons_cons, dot]
    have := cancel d x g τ (by simpa using h1) (by simpa using h2)
    simp only [vsub, vadd, smul] at this
    rw [this]; grind
  | [], [], [], _, _, _ => by simp [dot]
  | [], _ :: _, _, _, h1, _ => by simp at h1
  | _ :: _, [], _, _, h1, _ => by simp at h1
  | _, [], _ :: _, _, _, h2 => by simp at h2
  | _, _ :: _, [], _, _, h2 => by simp at h2

theorem length_vsub (u v : Vec) : (vsub u v).length = min u.length v.length := by simp [vsub]
theorem length_mulVec (A : Mat) (x : Vec) : (mulVec A x).length = A.length := by simp [mulVec]

/-! ## The solve -/

/-- `δᵀ (δ x)`, the Laplacian applied in factorised form. -/
def laplace (δ : Mat) (n : Nat) (x : Vec) : Vec := tmul δ (mulVec δ x) n

/-- The certificate that `x = Glue_τ b`: `x + τ δᵀ (δ x) = b`, with the dimensions it needs. -/
def checkGlue (δ : Mat) (n : Nat) (τ : Rat) (b x : Vec) : Bool :=
  δ.all (·.length == n) && x.length == n && b == vadd x (smul τ (laplace δ n x))

/-- The regularised descent objective. -/
def objective (δ : Mat) (τ : Rat) (b y : Vec) : Rat := normSq (vsub y b) + τ * normSq (mulVec δ y)

/-- **The gluing operator solves the descent problem.** A checked solution minimises the regularised objective, and
the excess of every other `y` is `‖y − x‖² + τ ‖δ (y − x)‖²`. -/
@[gaimua_req "GM-TOP-056"]
theorem glue_minimises (δ : Mat) (n : Nat) (τ : Rat) (b x : Vec) (hc : checkGlue δ n τ b x = true)
    (hτ : 0 ≤ τ) (y : Vec) (hy : y.length = n) :
    objective δ τ b y = objective δ τ b x + normSq (vsub y x) + τ * normSq (mulVec δ (vsub y x)) ∧
    objective δ τ b x ≤ objective δ τ b y := by
  simp only [checkGlue, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hrows, hx⟩, hb⟩ := hc
  have hg : (laplace δ n x).length = n := length_tmul δ (mulVec δ x) n (fun r hr => hrows r hr)
  have hbl : b.length = n := by rw [hb]; simp [length_vadd, length_smul, hx, hg]
  have hd : (vsub y x).length = n := by simp [length_vsub, hy, hx]
  have hr' : ∀ r ∈ δ, r.length = y.length := fun r h => by rw [hrows r h, hy]
  -- the two expansions
  have e1 := normSq_three y x b (by rw [hy, hbl]) (by rw [hx, hbl])
  have e2 := normSq_two (mulVec δ y) (mulVec δ x) (by simp [length_mulVec])
  rw [← mulVec_vsub δ y x hr' (by rw [hx, hy])] at e2
  -- the cross term vanishes
  have c1 : dot (vsub y x) (vsub x b) = -(τ * dot (vsub y x) (laplace δ n x)) := by
    rw [hb]; exact cancel _ _ _ τ (by rw [hd, hx]) (by rw [hg, hx])
  have c2 : dot (mulVec δ (vsub y x)) (mulVec δ x) = dot (vsub y x) (laplace δ n x) := by
    rw [dot_comm, dot_mulVec δ (mulVec δ x) (vsub y x) (fun r h => by rw [hrows r h, hd]) (by simp [length_mulVec]),
      hd, dot_comm]
    rfl
  have hn1 := normSq_nonneg (vsub y x)
  have hn2 := normSq_nonneg (mulVec δ (vsub y x))
  have hm : 0 ≤ τ * normSq (mulVec δ (vsub y x)) := Rat.mul_nonneg hτ hn2
  unfold objective
  rw [e1, e2, c2] at *
  constructor
  · rw [c1]; grind
  · rw [c1]; grind

/-- **At step size zero the operator is the identity.** -/
@[gaimua_req "GM-TOP-058"]
theorem glue_zero (δ : Mat) (n : Nat) (b x : Vec) (hc : checkGlue δ n 0 b x = true) : x = b := by
  simp only [checkGlue, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hrows, hx⟩, hb⟩ := hc
  have hg : (laplace δ n x).length = n := length_tmul δ (mulVec δ x) n (fun r hr => hrows r hr)
  rw [hb]
  have : ∀ (u g : Vec), g.length = u.length → u = vadd u (smul 0 g) := by
    intro u
    induction u with
    | nil => intro g _; simp [vadd]
    | cons a u ih =>
      intro g hg
      cases g with
      | nil => simp at hg
      | cons c g =>
        simp only [vadd, smul, List.map_cons, List.zipWith_cons_cons]
        have := ih g (by simpa using hg)
        simp only [vadd, smul] at this
        rw [List.cons.injEq]
        exact ⟨by grind, this⟩
  exact this x _ (by rw [hg, hx])

/-- `[GM-TOP-056]`: the system reads the embedding's restrictions; restriction parameters of its own are refused. -/
@[gaimua_req "GM-TOP-056"]
def system (ownRestrictions : Bool) (τ : Rat) : R Unit := do
  need (!ownRestrictions) "F-NUC-GEOMETRY-DUPLICATED"
    "the solver reads the restriction maps of the attention layer; a separate geometry would attend along one and glue along another"
  need (0 ≤ τ) "F-NUC-TAU-ASYMPTOTIC" "the step size is a non-negative rational"

/-! ## The step size: zero exactly, through the hard gate -/

/-- `[GM-TOP-058]`: the realised step size. A hard-gated parameterisation returns exactly zero below its threshold;
a parameterisation that only approaches zero is refused. -/
@[gaimua_req "GM-TOP-058"]
def stepSize (kind : String) (threshold raw : Rat) : R Rat :=
  if kind == "HardGated" then
    if raw ≤ threshold then .ok 0 else .ok raw
  else .error ("F-NUC-TAU-ASYMPTOTIC",
    s!"a {kind} parameterisation reaches zero only in a limit; the identity degeneration is attained through the hard gate")

theorem stepSize_zero (threshold raw : Rat) (h : raw ≤ threshold) : stepSize "HardGated" threshold raw = .ok 0 := by
  simp [stepSize, h]

/-! ## Refinement -/

/-- `[GM-TOP-066]`: a candidate block (its rows, on the vertex assignments) is admitted only when one of its rows is
not in the kernel of `δ`, that is, when it contributes on the essential subspace. -/
@[gaimua_req "GM-TOP-066"]
def admitRefinement (δ : Mat) (candidate : Mat) : R Unit :=
  need (candidate.any fun r => !isZero (mulVec δ r)) "F-NUC-REFINEMENT-INERT"
    "every row of the candidate lies in the global sections; the refinement contributes only inside the kernel and cannot help"

/-- **A refused candidate is inert.** If every row `r` of the candidate has `δ r = 0`, the candidate vanishes on
every vector `δᵀ y` of the essential subspace. -/
@[gaimua_req "GM-TOP-066"]
theorem inert_sound (δ : Mat) (n : Nat) (candidate : Mat) (y : Vec) (hrows : ∀ r ∈ δ, r.length = n)
    (hc : ∀ r ∈ candidate, r.length = n) (hy : δ.length = y.length)
    (hinert : ∀ r ∈ candidate, isZero (mulVec δ r) = true) :
    ∀ r ∈ candidate, dot r (tmul δ y n) = 0 := by
  intro r hr
  have hl := hc r hr
  rw [dot_comm, ← hl, ← dot_mulVec δ y r (fun r' h => by rw [hrows r' h, hl]) hy, dot_comm]
  exact dot_zero_of_isZero _ _ (hinert r hr)

end GaiMua.Glue
