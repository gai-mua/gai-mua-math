module

public import GaiMua.Core.Resource
public import GaiMua.Core.Math.Site

/-!
# Chapter 29: L0, the context site

* **Atomisation** (`[GM-TOP-009]`). An arbitrary relation on atoms (an entailment classifier's raw output) is closed
  transitively and quotiented by mutual reachability; the quotient is a partial order ([S02, §3.2.3, p. 635]), and
  it is validated by ALG-018 (`validatePoset`) rather than assumed. Contexts are the down-sets of the order; a
  context given as a span of the input (a set that is not down-closed) is refused.
* **Coverage is union** (`[GM-TOP-010]`): a family covers a context exactly when the union of its members is the
  context (`covers_union`). A similarity criterion is refused.
* **The certificate** (`[GM-TOP-207]`). The contexts, ordered by inclusion, with the union coverage, are a finite
  site; ALG-019 (`validateSieves`) verifies maximality, pullback stability and local character on it, so the
  coverage the layer emits is checked to be a Grothendieck topology. Down-sets of a poset are a frame, which is why
  the check passes; a lattice of linear subspaces is refused before any check.
* **Cover selection** (`[GM-TOP-013]`, `[GM-TOP-014]`, `[GM-TOP-019]`, `[GM-TOP-208]`). Greedy maximum coverage
  against a candidate bank is named relative maximum coverage, reports its ratio and the uncovered part as a demand
  signal, and returns `UNDETERMINED` for MSC. MSC status is granted only by the exact bounded verifier, holding the
  exact-cover, existence (minimality) and uniqueness witnesses (`msc_sound`).
-/

@[expose] public section

namespace GaiMua.Context

open Finite Site

/-! ## Atomisation -/

/-- Reachability under the reflexive-transitive closure, by `n` rounds of relaxation. -/
def reach (n : Nat) (rel : List (Nat × Nat)) : List (Nat × Nat) :=
  let base := (List.range n).map (fun i => (i, i)) ++ rel.filter (fun e => e.1 < n && e.2 < n)
  let step (r : List (Nat × Nat)) : List (Nat × Nat) :=
    (r ++ r.flatMap fun (e : Nat × Nat) => (r.filter fun (f : Nat × Nat) => f.1 == e.2).map fun (f : Nat × Nat) => (e.1, f.2)).eraseDups
  (List.range n).foldl (fun r _ => step r) base.eraseDups

/-- The representative of the class of an atom: the least atom mutually reachable from it. -/
def rep (n : Nat) (r : List (Nat × Nat)) (a : Nat) : Nat :=
  ((List.range n).find? fun b => r.contains (a, b) && r.contains (b, a)).getD a

/-- The quotient order on the class representatives. -/
def atomise (n : Nat) (rel : List (Nat × Nat)) : Poset :=
  let r := reach n rel
  let reps := ((List.range n).map (rep n r)).eraseDups
  ⟨reps, (reps.flatMap fun a => reps.filterMap fun b => if r.contains (a, b) then some (a, b) else none)⟩

/-! ## Contexts -/

def downClosed (P : Poset) (c : List Nat) : Bool := c.all fun w => P.objects.all fun x => !P.leq x w || c.contains x

def sameSet (a b : List Nat) : Bool := a.all b.contains && b.all a.contains

/-- `[GM-TOP-010]`: a family covers a context exactly when the union of its members is the context. -/
@[gaimua_req "GM-TOP-010"]
def covers (c : List Nat) (family : List (List Nat)) : Bool := sameSet c family.flatten

@[gaimua_req "GM-TOP-010"]
theorem covers_union (c : List Nat) (f : List (List Nat)) (h : covers c f = true) :
    (∀ x ∈ c, ∃ m ∈ f, x ∈ m) ∧ ∀ m ∈ f, ∀ x ∈ m, x ∈ c := by
  simp only [covers, sameSet, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.mem_flatten] at h
  exact ⟨h.1, fun m hm x hx => h.2 x ⟨m, hm, hx⟩⟩

/-- All down-sets of a poset (the contexts), each as the list of its members in the order of the objects. -/
def downSets (P : Poset) : List (List Nat) := (subsets P.objects).filter (downClosed P)

/-- The site of contexts: objects are the indices of the down-sets, ordered by inclusion; a sieve on `c` covers
when the union of its members is `c`. -/
def contextSite (P : Poset) : FinSite :=
  let ds := downSets P
  let idx := List.range ds.length
  let incl (i j : Nat) : Bool := (ds.getD i []).all (ds.getD j []).contains
  let Q : Poset := ⟨idx, idx.flatMap fun i => idx.filterMap fun j => if incl i j then some (i, j) else none⟩
  ⟨Q, idx.map fun u => (u, (allSieves Q u).filter fun s => covers (ds.getD u []) (s.map (ds.getD · []))),
   .coveringSieves⟩

/-- The bound of the exact fragment, a declared resource (`Resource.contexts`). -/
def maxContexts : Nat := Resource.contexts

inductive Lattice where
  | downSets
  | linearSubspaces
  deriving DecidableEq, Repr

/-- `[GM-TOP-009]`, `[GM-TOP-207]`, `[GM-TOP-011]`: build and certify the context site. -/
@[gaimua_req "GM-TOP-009" "GM-TOP-207" "GM-TOP-011"]
def buildSite (n : Nat) (rel : List (Nat × Nat)) (lattice : Lattice) : R (Poset × FinSite) := do
  need (lattice == .downSets) "F-CTX-LINEAR-COVERAGE"
    "a coverage is not constructed on a lattice of linear subspaces: it is not a frame, and pullback stability fails"
  let P := atomise n rel
  validatePoset P
  need ((downSets P).length ≤ maxContexts) "F-CTX-AXIOMS-UNCERTIFIED"
    s!"unsupported: the exact certificate is bounded to {maxContexts} contexts (resource envelope context_site.contexts)"
  let S := contextSite P
  match validateSieves S with
  | .error (_, d) => throw ("F-CTX-AXIOMS-UNCERTIFIED", s!"the coverage does not pass the axiom check: {d}")
  | .ok () => pure (P, S)

/-- A built site is certified: its coverage satisfies the three axioms, checked by ALG-019. -/
@[gaimua_req "GM-TOP-207"]
theorem buildSite_certified (n : Nat) (rel : List (Nat × Nat)) (l : Lattice) (P : Poset) (S : FinSite)
    (h : buildSite n rel l = .ok (P, S)) : validateSieves S = .ok () := by
  unfold buildSite at h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  simp only at h
  split at h
  · cases h
  · rename_i hv
    cases h
    exact hv

/-- `[GM-TOP-009]`: a context is a down-set of the committed order; a span of the input is refused. -/
@[gaimua_req "GM-TOP-009"]
def checkContext (P : Poset) (c : List Nat) : R Unit :=
  need (c.all P.objects.contains && downClosed P c) "F-CTX-SPAN-CONTEXT"
    "a context is a down-set of the committed atom order, not a span of the input"

/-! ## Cover selection -/

def gain (covered m : List Nat) : Nat := (m.filter (!covered.contains ·)).length

/-- Greedy maximum coverage of `target` by at most `k` members of the bank. -/
def greedy (target : List Nat) (bank : List (List Nat)) : Nat → List Nat → List Nat → List Nat × List Nat
  | 0, chosen, covered => (chosen, covered)
  | k + 1, chosen, covered =>
    let cand := (List.range bank.length).filter (!chosen.contains ·)
    let best := cand.foldl (fun b i =>
      if gain covered ((bank.getD i []).filter target.contains) > gain covered ((bank.getD b []).filter target.contains)
      then i else b) (cand.headD 0)
    if cand.isEmpty || gain covered ((bank.getD best []).filter target.contains) == 0 then (chosen, covered)
    else greedy target bank k (chosen ++ [best]) (covered ++ (bank.getD best []).filter (fun x => target.contains x && !covered.contains x))

structure Selection where
  chosen : List Nat
  uncovered : List Nat
  name : String
  msc : String
  ratio : String

/-- `[GM-TOP-013]`, `[GM-TOP-014]`, `[GM-TOP-019]`, `[GM-TOP-208]`: the executable routine. -/
@[gaimua_req "GM-TOP-013" "GM-TOP-014" "GM-TOP-019" "GM-TOP-208"]
def selectGreedy (target : List Nat) (bank : List (List Nat)) (k : Nat) : Selection :=
  let (chosen, covered) := greedy target bank k [] []
  ⟨chosen, target.filter (!covered.contains ·), "RelativeMaximumCoverage", "UNDETERMINED",
   "1 - (1 - 1/k)^k >= 1 - 1/e of the optimum of relative maximum coverage (monotone submodular objective)"⟩

/-- The greedy routine never grants MSC status and never calls its result a minimal sufficient cover. -/
@[gaimua_req "GM-TOP-208" "GM-TOP-013"]
theorem selectGreedy_not_msc (t : List Nat) (b : List (List Nat)) (k : Nat) :
    (selectGreedy t b k).msc = "UNDETERMINED" ∧ (selectGreedy t b k).name = "RelativeMaximumCoverage" := by
  simp [selectGreedy]

/-- The binomial coefficient, the number of families of size `k` in a bank of `n`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- The sub-lists of length `k`, keeping order. -/
def combinations : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: l => (combinations k l).map (a :: ·) ++ combinations (k + 1) l

/-- The exact bounded verifier of MSC: the family is an exact cover of the target, no proper subfamily covers
(existence of a minimal family), and no other family of the bank of the same size covers (uniqueness). -/
@[gaimua_req "GM-TOP-208"]
def verifyMsc (target : List Nat) (bank : List (List Nat)) (family : List Nat) (injectivity : Bool) : R Unit := do
  need injectivity "F-CTX-MSC-UNWITNESSED" "MSC needs the absolute target and the injectivity witness"
  need (bank.length ≤ Resource.mscBank && family.all (· < bank.length) && decide family.Nodup) "F-CTX-MSC-UNWITNESSED"
    s!"unsupported: the exact bounded reference admits banks of at most {Resource.mscBank} members (resource envelope msc.bank)"
  need (choose bank.length family.length ≤ Resource.mscCandidates) "F-CTX-MSC-UNWITNESSED"
    s!"unsupported: the uniqueness witness would examine more than {Resource.mscCandidates} families (resource envelope msc.candidates)"
  let members (f : List Nat) := f.map (bank.getD · [])
  need (covers target (members family)) "F-CTX-MSC-UNWITNESSED" "exact-cover witness: the union is not the target"
  need ((subsets family).all fun f => f.length == family.length || !covers target (members f)) "F-CTX-MSC-UNWITNESSED"
    "existence witness: a proper subfamily already covers the target"
  need ((combinations family.length (List.range bank.length)).all fun f =>
      sameSet f family || !covers target (members f)) "F-CTX-MSC-UNWITNESSED"
    "uniqueness witness: another family of the same size covers the target"

/-- A granted MSC is an exact cover, and no proper subfamily of it covers the target. -/
@[gaimua_req "GM-TOP-208"]
theorem msc_sound (t : List Nat) (b : List (List Nat)) (f : List Nat) (i : Bool) (h : verifyMsc t b f i = .ok ()) :
    covers t (f.map (b.getD · [])) = true ∧
      ∀ g ∈ subsets f, g.length ≠ f.length → covers t (g.map (b.getD · [])) = false := by
  unfold verifyMsc at h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨-, h⟩ := need_bind_ok h
  obtain ⟨hc, h⟩ := need_bind_ok h
  obtain ⟨hm, -⟩ := need_bind_ok h
  refine ⟨hc, fun g hg hne => ?_⟩
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm
  rcases hm g hg with e | e
  · exact absurd e hne
  · exact e

end GaiMua.Context
