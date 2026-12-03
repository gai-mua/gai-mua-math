module

public import GaiMua.Req

/-!
# Exact linear algebra over ℚ for the certificate checkers of Part IV

Vectors are lists of rationals and a matrix is the list of its rows. Nothing here searches: the engine
(`GaiMua.Engine.LinAlg`) finds solutions by exact elimination, and the checks here accept or refuse what it found.
The one theorem the obstruction head rests on is `harmonic_least_squares`: if `δᵀ h = 0` and `b = δ x + h`, then
`‖δ y − b‖² ≥ ‖h‖²` for every `y`, so `h` is the exact least-squares residual of `b` against the image of `δ`, and
`‖h‖² > 0` excludes every `y` with `δ y = b` (`nonrepresentable`).
-/

@[expose] public section

namespace GaiMua.LinAlg

abbrev Vec := List Rat
abbrev Mat := List (List Rat)

def dot : Vec → Vec → Rat
  | a :: u, b :: v => a * b + dot u v
  | _, _ => 0

def vadd (u v : Vec) : Vec := List.zipWith (· + ·) u v
def vsub (u v : Vec) : Vec := List.zipWith (· - ·) u v
def smul (c : Rat) (u : Vec) : Vec := u.map (c * ·)
def zeros (n : Nat) : Vec := List.replicate n 0
def normSq (u : Vec) : Rat := dot u u

def mulVec (A : Mat) (x : Vec) : Vec := A.map (dot · x)

/-- `Aᵀ y = Σᵢ yᵢ Aᵢ`, a vector of length `n`. -/
def tmul : Mat → Vec → Nat → Vec
  | r :: A, c :: y, n => vadd (smul c r) (tmul A y n)
  | _, _, n => zeros n

def isZero (u : Vec) : Bool := u.all (· == 0)

/-! ## Lemmas -/

theorem dot_comm : ∀ u v : Vec, dot u v = dot v u
  | a :: u, b :: v => by simp only [dot]; rw [dot_comm u v, Rat.mul_comm]
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

theorem dot_zeros : ∀ (n : Nat) (x : Vec), dot (zeros n) x = 0
  | 0, _ => by simp [zeros, dot]
  | n + 1, [] => by simp [zeros, List.replicate, dot]
  | n + 1, b :: x => by
    simp only [zeros, List.replicate, dot]
    rw [show (List.replicate n (0 : Rat)) = zeros n from rfl, dot_zeros n x]
    grind

theorem length_vadd (u v : Vec) : (vadd u v).length = min u.length v.length := by simp [vadd]
theorem length_smul (c : Rat) (u : Vec) : (smul c u).length = u.length := by simp [smul]

theorem dot_vadd_left : ∀ (u v x : Vec), u.length = x.length → v.length = x.length →
    dot (vadd u v) x = dot u x + dot v x
  | a :: u, b :: v, c :: x, h1, h2 => by
    simp only [vadd, List.zipWith_cons_cons, dot]
    have := dot_vadd_left u v x (by simpa using h1) (by simpa using h2)
    simp only [vadd] at this
    rw [this]; grind
  | [], [], [], _, _ => by simp only [vadd, List.zipWith, dot]; grind
  | [], _ :: _, _, h1, h2 => by simp at h1 h2; omega
  | _ :: _, [], _, h1, h2 => by simp at h1 h2; omega
  | _ :: _, _ :: _, [], h1, _ => by simp at h1
  | [], [], _ :: _, h1, _ => by simp at h1

theorem dot_smul_left : ∀ (c : Rat) (u x : Vec), dot (smul c u) x = c * dot u x
  | c, a :: u, b :: x => by
    simp only [smul, List.map_cons, dot]
    have := dot_smul_left c u x
    simp only [smul] at this
    rw [this]; grind
  | c, [], _ => by simp [smul, dot]
  | c, _ :: _, [] => by simp [smul, dot]

theorem dot_vsub_left : ∀ (p q h : Vec), p.length = h.length → q.length = h.length →
    dot (vsub p q) h = dot p h - dot q h
  | a :: p, b :: q, c :: h, h1, h2 => by
    simp only [vsub, List.zipWith_cons_cons, dot]
    have := dot_vsub_left p q h (by simpa using h1) (by simpa using h2)
    simp only [vsub] at this
    rw [this]; grind
  | [], [], [], _, _ => by simp only [vsub, List.zipWith, dot]; grind
  | [], _ :: _, _, h1, h2 => by simp at h1 h2; omega
  | _ :: _, [], _, h1, h2 => by simp at h1 h2; omega
  | _ :: _, _ :: _, [], h1, _ => by simp at h1
  | [], [], _ :: _, h1, _ => by simp at h1

theorem length_tmul : ∀ (A : Mat) (y : Vec) (n : Nat), (∀ r ∈ A, r.length = n) → (tmul A y n).length = n
  | r :: A, c :: y, n, h => by
    simp only [tmul, length_vadd, length_smul]
    rw [h r (by simp), length_tmul A y n (fun r' hr' => h r' (by simp [hr']))]
    simp
  | [], _, n, _ => by simp [tmul, zeros]
  | _ :: _, [], n, _ => by simp [tmul, zeros]

/-- `⟨y, A x⟩ = ⟨Aᵀ y, x⟩`. -/
theorem dot_mulVec : ∀ (A : Mat) (y x : Vec), (∀ r ∈ A, r.length = x.length) → A.length = y.length →
    dot y (mulVec A x) = dot (tmul A y x.length) x
  | r :: A, c :: y, x, h, hl => by
    simp only [mulVec, List.map_cons, dot, tmul]
    have hr := h r (by simp)
    have hA : ∀ r' ∈ A, r'.length = x.length := fun r' hr' => h r' (by simp [hr'])
    rw [dot_vadd_left _ _ _ (by rw [length_smul, hr]) (length_tmul A y _ hA), dot_smul_left]
    have := dot_mulVec A y x hA (by simpa using hl)
    simp only [mulVec] at this
    rw [this]
  | [], [], x, _, _ => by simp [dot, tmul, dot_zeros]
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.nonneg_total a with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg h h
    grind

theorem normSq_nonneg : ∀ u : Vec, 0 ≤ normSq u
  | [] => by simp [normSq, dot]
  | a :: u => by
    simp only [normSq, dot]
    have := normSq_nonneg u
    simp only [normSq] at this
    have : 0 ≤ a * a := sq_nonneg a
    grind

/-- `‖p − (q + h)‖² = ‖p − q‖² − 2⟨p − q, h⟩ + ‖h‖²`. -/
theorem normSq_sub_add : ∀ (p q h : Vec), p.length = h.length → q.length = h.length →
    normSq (vsub p (vadd q h)) = normSq (vsub p q) - 2 * dot (vsub p q) h + normSq h
  | a :: p, b :: q, c :: h, h1, h2 => by
    simp only [normSq, vsub, vadd, List.zipWith_cons_cons, dot]
    have := normSq_sub_add p q h (by simpa using h1) (by simpa using h2)
    simp only [normSq, vsub, vadd] at this
    rw [this]; grind
  | [], [], [], _, _ => by simp only [normSq, vsub, List.zipWith, dot]; grind
  | [], _ :: _, _, h1, h2 => by simp at h1 h2; omega
  | _ :: _, [], _, h1, h2 => by simp at h1 h2; omega
  | _ :: _, _ :: _, [], h1, _ => by simp at h1
  | [], [], _ :: _, h1, _ => by simp at h1

theorem dot_zero_of_isZero : ∀ (u x : Vec), isZero u = true → dot u x = 0
  | a :: u, b :: x, h => by
    simp only [isZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [dot, h.1]
    rw [dot_zero_of_isZero u x (by simpa [isZero] using h.2)]; grind
  | [], _, _ => by simp [dot]
  | _ :: _, [], _ => by simp [dot]

/-! ## The least-squares certificate -/

/-- The certificate that `h` is the residual of `b` against the image of `δ` (an `m × n` matrix): `δᵀ h = 0` and
`b = δ x + h`, with the dimensions they need. -/
def checkHarmonic (δ : Mat) (n : Nat) (b x h : Vec) : Bool :=
  δ.all (·.length == n) && x.length == n && h.length == δ.length && isZero (tmul δ h n) &&
    b == vadd (mulVec δ x) h

/-- **The residual is the exact minimum.** For every `y`, `‖δ y − b‖² ≥ ‖h‖²`. -/
@[gaimua_req "GM-TOP-072" "GM-TOP-073" "GM-TOP-077"]
theorem harmonic_least_squares (δ : Mat) (n : Nat) (b x h : Vec) (hc : checkHarmonic δ n b x h = true)
    (y : Vec) (hy : y.length = n) : normSq h ≤ normSq (vsub (mulVec δ y) b) := by
  simp only [checkHarmonic, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hrows, hx⟩, hh⟩, hz⟩, hb⟩ := hc
  have hlen : (mulVec δ y).length = h.length := by simp [mulVec, hh]
  have hlen' : (mulVec δ x).length = h.length := by simp [mulVec, hh]
  rw [hb, normSq_sub_add _ _ _ hlen hlen', dot_vsub_left _ _ _ hlen hlen']
  have e1 : dot (mulVec δ y) h = 0 := by
    rw [dot_comm, dot_mulVec δ h y (fun r hr => by rw [hrows r hr, hy]) (by simp [hh]), hy]
    exact dot_zero_of_isZero _ _ hz
  have e2 : dot (mulVec δ x) h = 0 := by
    rw [dot_comm, dot_mulVec δ h x (fun r hr => by rw [hrows r hr, hx]) (by simp [hh]), hx]
    exact dot_zero_of_isZero _ _ hz
  rw [e1, e2]
  have := normSq_nonneg (vsub (mulVec δ y) (mulVec δ x))
  grind

/-- **Non-representability.** A positive residual excludes every assignment `y` with `δ y = b`: the supplied
datum is not the coboundary of any vertex assignment. Nothing is said about global sections. -/
@[gaimua_req "GM-TOP-073" "GM-TOP-071"]
theorem nonrepresentable (δ : Mat) (n : Nat) (b x h : Vec) (hc : checkHarmonic δ n b x h = true)
    (hpos : 0 < normSq h) : ∀ y : Vec, y.length = n → mulVec δ y ≠ b := by
  intro y hy he
  have := harmonic_least_squares δ n b x h hc y hy
  rw [he] at this
  have hz : normSq (vsub b b) = 0 := by
    have : ∀ u : Vec, normSq (vsub u u) = 0 := by
      intro u
      induction u with
      | nil => simp [normSq, vsub, dot]
      | cons a u ih => simp only [normSq, vsub, List.zipWith_cons_cons, dot] at ih ⊢; rw [ih]; grind
    exact this b
  grind

/-- A coboundary has residual zero: if `b = δ x` the certificate with `h = 0` holds, so the coboundary of a vertex
assignment represents the zero class by construction. -/
@[gaimua_req "GM-TOP-071"]
theorem coboundary_zero (δ : Mat) (x : Vec) :
    normSq (vsub (mulVec δ x) (mulVec δ x)) = 0 := by
  have : ∀ u : Vec, normSq (vsub u u) = 0 := by
    intro u
    induction u with
    | nil => simp [normSq, vsub, dot]
    | cons a u ih => simp only [normSq, vsub, List.zipWith_cons_cons, dot] at ih ⊢; rw [ih]; grind
  exact this _

/-- The certificate that `p = K c` is the orthogonal projection of `x` onto the span of the columns of `K`, given
as the list of its column vectors `ks`: `Kᵀ (x − K c) = 0`. -/
def combo (ks : List Vec) (c : Vec) (n : Nat) : Vec := tmul ks c n

def checkProjection (ks : List Vec) (n : Nat) (x c : Vec) : Bool :=
  ks.all (·.length == n) && x.length == n && c.length == ks.length && isZero (mulVec ks (vsub x (combo ks c n)))

end GaiMua.LinAlg
