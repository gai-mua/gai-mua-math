module

public import GaiMua.Core.Kernel.LinAlg
public import GaiMua.Core.Math.Finite
public import GaiMua.Core.Licence.Records

/-!
# Chapter 32: L5, the obstruction head, exactly over ℚ

The nerve of the selected cover carries vertex stalks `ℚ^{d_v}`, edge stalks `ℚ^{d_e}` and restriction maps; its
coboundary `δ₀` sends a vertex assignment to the differences `F_{t→e} x_t − F_{s→e} x_s` on the oriented edges. With
triple overlaps retained, `δ₁` sends an edge cochain to its signed sums on the triangles (constant stalks).

**The gate (§32.5, `[GM-TOP-075]`, `[GM-TOP-076]`).** An edge datum is admitted only through the
`IndependentEdgeDatum` record with all its required fields; a datum lacking one returns `Undetermined` and emits
no class. A datum derived from vertex values is refused (`F-OBS-VERTEX-DERIVED`): its residual is zero by
construction (`LinAlg.coboundary_zero`).

**The certificate (§32.4).** The engine supplies `x`, `h` (and, with triangles, `z`); the head checks
`δ₀ᵀ h = 0` and `b′ = δ₀ x + h`, where `b′ = b − δ₁ᵀ z` is the projection of the datum onto the cocycles and
`δ₁ b′ = 0`. Only then is the class reported, with status `CertifiedExactCocycle`; otherwise the status is
`Undetermined` and nothing is manufactured. `head_sound`: the reported right residual is the exact minimum of
`‖δ₀ y − b′‖²`, and when it is positive no vertex assignment reproduces the datum (`[GM-TOP-073]`: the conclusion
is non-representability of the supplied datum, not the absence of a global section). The curl residual `‖δ₁ᵀ z‖²`
is reported separately (`[GM-TOP-072]`).

**Two sides (§32.8).** The left residual is the norm of the projection of the reconstruction onto the global
sections (the kernel of `δ₀`), checked through `checkProjection`; the categorical status is `Open`
(`[GM-TOP-083]`, `[GM-TOP-084]`). The answer gate reads the normalised right residual only (`[GM-TOP-086]`); an
output consuming the reconstruction is gated on the left residual as well (`[GM-TOP-087]`).
-/

@[expose] public section

namespace GaiMua.Obstruction

open LinAlg Finite

structure Edge where
  id : String
  src : Nat
  tgt : Nat
  dim : Nat
  fsrc : Mat
  ftgt : Mat

structure Nerve where
  vertices : List (Nat × Nat)
  edges : List Edge
  /-- each triangle: its edges with the sign of each in its boundary -/
  triangles : List (String × List (Nat × Int))

namespace Nerve

def vdim (N : Nerve) (v : Nat) : Nat := (N.vertices.lookup v).getD 0
def cols (N : Nerve) : Nat := (N.vertices.map (·.2)).sum
/-- The column offset of a vertex. -/
def voff (N : Nerve) (v : Nat) : Nat :=
  ((N.vertices.takeWhile (·.1 != v)).map (·.2)).sum

/-- The rows of `δ₀` for one edge: `F_t` at the target's columns, `−F_s` at the source's. -/
def edgeRows (N : Nerve) (e : Edge) : Mat :=
  (List.range e.dim).map fun i => (List.range N.cols).map fun c =>
    let so := N.voff e.src; let to := N.voff e.tgt
    (if to ≤ c && c < to + N.vdim e.tgt then (e.ftgt.getD i []).getD (c - to) 0 else 0) -
    (if so ≤ c && c < so + N.vdim e.src then (e.fsrc.getD i []).getD (c - so) 0 else 0)

def delta0 (N : Nerve) : Mat := N.edges.flatMap N.edgeRows
def rows (N : Nerve) : Nat := (N.edges.map (·.dim)).sum
def eoff (N : Nerve) (k : Nat) : Nat := ((N.edges.take k).map (·.dim)).sum

/-- `δ₁` for constant stalks: each triangle row block is the signed sum of the identity on its edges' blocks. -/
def delta1 (N : Nerve) (d : Nat) : Mat :=
  N.triangles.flatMap fun (_, es) => (List.range d).map fun i => (List.range N.rows).map fun c =>
    (es.map fun (k, s) => if c == N.eoff k + i then (s : Rat) else 0).sum

def wellFormed (N : Nerve) : Bool :=
  decide (N.vertices.map (·.1)).Nodup && N.vertices.all (·.2 > 0) &&
  N.edges.all (fun e => (N.vertices.lookup e.src).isSome && (N.vertices.lookup e.tgt).isSome && e.dim > 0 &&
    e.fsrc.length == e.dim && e.fsrc.all (·.length == N.vdim e.src) &&
    e.ftgt.length == e.dim && e.ftgt.all (·.length == N.vdim e.tgt)) &&
  N.triangles.all (fun (_, es) => es.all fun (k, s) => k < N.edges.length && (s == 1 || s == -1))

/-- Constant stalks of one dimension `d` on every edge: the profile in which `δ₁` is supported. -/
def constantEdgeDim (N : Nerve) : Option Nat :=
  match N.edges with
  | [] => none
  | e :: rest => if rest.all (·.dim == e.dim) then some e.dim else none

end Nerve

/-- What the engine supplies: a reconstruction, the residual, the coexact coefficients, the kernel basis with the
projection coefficients of the reconstruction, and the cycle basis. -/
structure Certificate where
  x : Vec
  h : Vec
  z : Vec
  kernel : List Vec
  proj : Vec
  cycles : List Vec

inductive Status where
  | certifiedExactCocycle
  | undetermined (reason : String)

/-- The cocycle part of the datum that the certificate projects onto: `b − δ₁ᵀ z` with triangles, `b` without. -/
def cocyclePart (N : Nerve) (b : Vec) (c : Certificate) : Vec :=
  match N.constantEdgeDim with
  | some d => if N.triangles.isEmpty then b else vsub b (tmul (N.delta1 d) c.z N.rows)
  | none => b

/-- The checks of the head on a supplied certificate, for datum `b`. -/
def checks (N : Nerve) (b : Vec) (c : Certificate) : Bool :=
  let δ := N.delta0
  let n := N.cols
  let b' := cocyclePart N b c
  checkHarmonic δ n b' c.x c.h && N.wellFormed && b.length == N.rows &&
    (N.triangles.isEmpty || match N.constantEdgeDim with
      | some d => c.z.length == (N.delta1 d).length && isZero (mulVec (N.delta1 d) b')
      | none => false) &&
    c.kernel.all (fun k => k.length == n && isZero (mulVec δ k)) &&
    checkProjection c.kernel n c.x c.proj &&
    c.cycles.all (fun w => w.length == N.rows && isZero (tmul δ w n))

/-- **The head reports only what it has checked.** A certified class has, as its right residual, the exact minimum
of `‖δ₀ y − b′‖²` over all vertex assignments, and a positive residual excludes every one of them. -/
@[gaimua_req "GM-TOP-073" "GM-TOP-075" "GM-TOP-077" "GM-TOP-072"]
theorem head_sound (N : Nerve) (b : Vec) (c : Certificate) (hc : checks N b c = true) :
    (∀ y : Vec, y.length = N.cols → normSq c.h ≤ normSq (vsub (mulVec N.delta0 y) (cocyclePart N b c))) ∧
    (0 < normSq c.h → ∀ y : Vec, y.length = N.cols → mulVec N.delta0 y ≠ cocyclePart N b c) := by
  have hh : checkHarmonic N.delta0 N.cols (cocyclePart N b c) c.x c.h = true := by
    simp only [checks, Bool.and_eq_true] at hc
    exact hc.1.1.1.1.1.1
  exact ⟨fun y hy => harmonic_least_squares _ _ _ _ _ hh y hy,
    fun hp => nonrepresentable _ _ _ _ _ hh hp⟩

/-! ## Chapter 36: baseline weights on a rollout nerve, exactly -/

/-- The variance of the advantage of rollout `i` under weights `w`: `cᵀ S c` with `c = eᵢ − w`. -/
def advantageVariance (S : Mat) (i : Nat) (w : Vec) : Rat :=
  let c := (List.range S.length).map fun j => (if j == i then 1 else 0) - w.getD j 0
  dot c (mulVec S c)

/-- The covariance condition under which the uniform leave-one-out weights are optimal ([S02, §6.2.5, p. 1364]):
the row sums of the covariance of the other rewards, corrected by the covariance with the held-out rollout, are
constant (`S′ 1 − (G−1) s` constant, the stationarity of the uniform weights). -/
def uniformCondition (S : Mat) (i : Nat) : Bool :=
  let others := (List.range S.length).filter (· != i)
  let corrected := others.map fun j =>
    (others.map fun k => (S.getD j []).getD k 0).sum - ((others.length : Rat)) * (S.getD j []).getD i 0
  match corrected with
  | [] => true
  | a :: rest => rest.all (· == a)

/-- `[GM-TOP-162]`: uniform weights are reported optimal only with the covariance condition verified. -/
@[gaimua_req "GM-TOP-162"]
def reportBaseline (S : Mat) (i : Nat) (claimOptimal : Bool) : R Unit :=
  if claimOptimal && !uniformCondition S i then
    .error ("F-ADV-UNIFORM-AS-OPTIMAL", "the uniform leave-one-out weights are reported optimal without the covariance condition; it fails here")
  else .ok ()

/-- `[GM-TOP-163]`: the effective size of a group in charts of equal size `m` with within-chart correlation `ρ`:
`G / (1 + (m − 1) ρ)`. -/
@[gaimua_req "GM-TOP-163"]
def effectiveSize (g m : Nat) (ρ : Rat) : Rat := (g : Rat) / (1 + ((m : Rat) - 1) * ρ)

end GaiMua.Obstruction
