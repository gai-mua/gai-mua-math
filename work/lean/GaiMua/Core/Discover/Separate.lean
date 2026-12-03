module

public import GaiMua.Core.Attack.Certified

/-!
# The generation space of a not-separated obstruction: refine the cover, enrich the stalk (M4-3; M4-PLAN §1.3)

A certified `localInvariant` obstruction (`GaiMua.Attack.localInvariant_sound`) is a pair of diagonal forms over ℚ
with the same rank and the same local data at the listed primes and different signatures: the stalks of the cover
`{ℚ_p : p listed}` do not separate them. The type of the obstruction determines two generation actions, and this
module proves what each achieves.

* **Refine the cover** (`refine_separates`): add a prime at which the two forms have different local data; the
  refined pair is no longer a certificate. The search for such a prime is guided by the certificate itself — it is
  the pair the engine must separate.
* **Enrich the stalk** (`enrich_separates`): add an invariant on which the two forms differ; the pair is no longer
  undecided by the enriched data.

When no obstruction is left on a finite space of forms, the result is a judgment about the whole space
(`checkDetermines`, `determines_sound`): any two forms of the space with the same local data at the listed primes
have the same signature. On the space of rank-2 forms with entries `±1, ±2` this holds with the prime 2 and fails
without it; on rank 4 it fails with every prime (`⟨1,1,1,1⟩` and `⟨−1,−1,−1,−1⟩` are isometric over every `ℚ_p`), the
boundary the product formula draws (local data determine `s₊ − s₋` only modulo 8).
-/

@[expose] public section

namespace GaiMua.Discover

open GaiMua.Attack

/-- **Refining the cover separates.** If the two forms have different local data at `p`, the pair is no
`localInvariant` certificate for any list of primes containing `p`. -/
@[gaimua_req "GM-TGD-004"]
theorem refine_separates (f g : List Int) (primes : List Nat) (p : Nat) (h : localAt f p ≠ localAt g p) :
    checkLocalInvariant f g (p :: primes) = false := by
  simp [checkLocalInvariant, h]

/-- A pair undecided by a stalk `inv`: the same invariants, different signatures. -/
def undecided {α : Type} [DecidableEq α] (inv : List Int → α) (f g : List Int) : Bool :=
  decide (inv f = inv g) && signs f != signs g

/-- **Enriching the stalk separates.** If a new invariant `inv'` differs on the pair, the pair is not undecided by
the enriched stalk `(inv, inv')`. -/
@[gaimua_req "GM-TGD-004"]
theorem enrich_separates {α β : Type} [DecidableEq α] [DecidableEq β] (inv : List Int → α) (inv' : List Int → β)
    (f g : List Int) (h : inv' f ≠ inv' g) : undecided (fun x => (inv x, inv' x)) f g = false := by
  simp [undecided, h]

/-- The diagonal forms of rank `k` with entries from `es`, each multiset once (as nondecreasing lists in the order
of `es`). -/
def multichoose : List Int → Nat → List (List Int)
  | [], 0 => [[]]
  | [], _ + 1 => []
  | a :: rest, k => (List.range (k + 1)).flatMap fun m => (multichoose rest (k - m)).map (List.replicate m a ++ ·)

/-- The local data of a form at every listed prime. -/
def localData (f : List Int) (primes : List Nat) : List (Nat × (Nat × Int) × Int) := primes.map (localAt f)

/-- On the forms of rank `k` with entries from `es` (all nonzero), the local data at `primes` determine the
signature: no two forms have the same data and different signatures. -/
def checkDetermines (es : List Int) (k : Nat) (primes : List Nat) : Bool :=
  let fs := multichoose es k
  es.all (· != 0) && !primes.isEmpty && primes.all isPrime &&
    fs.all fun f => fs.all fun g => localData f primes != localData g primes || signs f == signs g

/-- **Soundness of the determination judgment.** -/
@[gaimua_req "GM-TGD-004"]
theorem determines_sound (es : List Int) (k : Nat) (primes : List Nat) (h : checkDetermines es k primes = true) :
    ∀ f ∈ multichoose es k, ∀ g ∈ multichoose es k, (∀ p ∈ primes, localAt f p = localAt g p) →
      signs f = signs g := by
  intro f hf g hg hp
  simp only [checkDetermines, Bool.and_eq_true, List.all_eq_true] at h
  have hfg := h.2 f hf g hg
  have heq : localData f primes = localData g primes := List.map_inj_left.mpr hp
  simpa [heq] using hfg

/-! ## When refining is useless: change the topology (L3) -/

/-- **Refinement is useless up to a bound**: the pair is undecided, and at every prime up to `bound` the two forms
have the same local data, so no refinement of the cover by such a prime separates them (§31.8). The certificate
triggers the change of topology: the real place is added to the site, its stalk being the signature. -/
def checkRefinementUseless (f g : List Int) (primes : List Nat) (bound : Nat) : Bool :=
  checkLocalInvariant f g primes &&
    (List.range (bound + 1)).all fun p => !isPrime p || localAt f p == localAt g p

/-- **Soundness of the refinement-useless certificate.** -/
@[gaimua_req "GM-TGD-004"]
theorem refinement_useless_sound (f g : List Int) (primes : List Nat) (bound : Nat)
    (h : checkRefinementUseless f g primes bound = true) :
    ∀ p, p ≤ bound → isPrime p = true → checkLocalInvariant f g (p :: primes) = true := by
  intro p hp hpr
  simp only [checkRefinementUseless, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨hc, hall⟩ := h
  have hl : localAt f p = localAt g p := (hall p (by omega)).resolve_left (by simp [hpr])
  simp only [checkLocalInvariant, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc ⊢
  simp_all

/-- **The real place separates** what no finite place does: its stalk is the signature. The descent obligation of the
change of topology is that a conclusion drawn with the real place is stated with it (it is not a statement about
the finite places alone). -/
@[gaimua_req "GM-TGD-004"]
theorem real_place_separates (f g : List Int) (primes : List Nat) (h : checkLocalInvariant f g primes = true) :
    signs f ≠ signs g := (localInvariant_sound f g primes h).2.2

/-! ## Determination modulo `q`: the judgment a conjecture is falsified against (M4-5) -/

/-- The number of negative entries `s₋`. -/
def negs (f : List Int) : Nat := (signs f).2

/-- On the forms of rank `k` with entries from `es`, equal local data at `primes` force `s₋ ≡ s₋' (mod q)`. -/
def checkDeterminesMod (es : List Int) (k : Nat) (primes : List Nat) (q : Nat) : Bool :=
  let fs := multichoose es k
  es.all (· != 0) && !primes.isEmpty && primes.all isPrime && 0 < q &&
    fs.all fun f => fs.all fun g => localData f primes != localData g primes || negs f % q == negs g % q

/-- **Soundness of determination modulo `q`.** -/
@[gaimua_req "GM-TGD-004"]
theorem determinesMod_sound (es : List Int) (k : Nat) (primes : List Nat) (q : Nat)
    (h : checkDeterminesMod es k primes q = true) :
    ∀ f ∈ multichoose es k, ∀ g ∈ multichoose es k, (∀ p ∈ primes, localAt f p = localAt g p) →
      negs f % q = negs g % q := by
  intro f hf g hg hp
  simp only [checkDeterminesMod, Bool.and_eq_true, List.all_eq_true] at h
  have hfg := h.2 f hf g hg
  have heq : localData f primes = localData g primes := List.map_inj_left.mpr hp
  simpa [heq] using hfg

theorem negs_le (f : List Int) : negs f ≤ f.length := by
  simp only [negs, signs]
  exact List.length_filter_le _ _

theorem signs_of_negs (f : List Int) (hf : f.all (· != 0) = true) : (signs f).1 = f.length - negs f := by
  simp only [negs, signs]
  induction f with
  | nil => simp
  | cons a f ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at hf
    have := ih hf.2
    have hle := List.length_filter_le (· < (0 : Int)) f
    by_cases ha : 0 < a
    · have : ¬ a < 0 := by omega
      simp_all
      omega
    · have : a < 0 := by omega
      simp_all

/-- **Determination modulo `q` decides the signature below rank `q`.** For nondegenerate forms of the same rank
`n < q`, `s₋ ≡ s₋' (mod q)` forces equal signatures: the implication a conjecture of the form "the local data
determine `s₋` modulo `q`" carries to every rank below `q`. -/
@[gaimua_req "GM-TGD-004"]
theorem mod_determines (f g : List Int) (q : Nat) (hf : f.all (· != 0) = true) (hg : g.all (· != 0) = true)
    (hl : f.length = g.length) (hq : f.length < q) (h : negs f % q = negs g % q) : signs f = signs g := by
  have h1 := negs_le f
  have h2 := negs_le g
  have e : negs f = negs g := by
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  have p1 := signs_of_negs f hf
  have p2 := signs_of_negs g hg
  ext
  · rw [p1, p2, e, hl]
  · exact e

/-! ## Controls (decided by the kernel) -/

/-- Rank 2, entries `±1, ±2`: the prime 2 decides the signature. -/
@[gaimua_req "GM-TGD-004"]
theorem determines_rank2_at_2 : checkDetermines [-2, -1, 1, 2] 2 [2] = true := by decide +kernel

/-- The same space without 2: `⟨1, 1⟩` and `⟨−1, −1⟩` agree at 3, 5 and 7. -/
@[gaimua_req "GM-TGD-004"]
theorem determines_rank2_without_2 : checkDetermines [-2, -1, 1, 2] 2 [3, 5, 7] = false := by decide +kernel

/-- Rank 4, entries `±1`: the prime 2 does not decide it (`⟨1,1,1,1⟩` against `⟨−1,−1,−1,−1⟩`). -/
@[gaimua_req "GM-TGD-004"]
theorem determines_rank4_fails : checkDetermines [-1, 1] 4 [2, 3] = false := by decide +kernel

/-- The refinement control: at 2 the certified pair of `localInvariant_positive` has different local data. -/
@[gaimua_req "GM-TGD-004"]
theorem refine_at_2 : localAt [1, 1] 2 ≠ localAt [-1, -1] 2 := by decide

/-- `⟨1,1,1,1⟩` and `⟨−1,−1,−1,−1⟩` agree at every prime up to 13: refining is useless, the real place is needed. -/
@[gaimua_req "GM-TGD-004"]
theorem rank4_refinement_useless : checkRefinementUseless [1, 1, 1, 1] [-1, -1, -1, -1] [3] 13 = true := by
  decide +kernel

/-- Rank 4, entries `±1, 2`, at 2 and 3: `s₋` is determined modulo 4 but not modulo 8. -/
@[gaimua_req "GM-TGD-004"]
theorem rank4_mod4 : checkDeterminesMod [-1, 1, 2] 4 [2, 3] 4 = true ∧ checkDeterminesMod [-1, 1, 2] 4 [2, 3] 8 = false := by
  decide +kernel

/-- The negative control: for `⟨1, 1⟩` against `⟨−1, −1⟩` the prime 2 separates, so refining is not useless. -/
@[gaimua_req "GM-TGD-004"]
theorem rank2_refinement_not_useless : checkRefinementUseless [1, 1] [-1, -1] [3] 13 = false := by decide +kernel

end GaiMua.Discover
