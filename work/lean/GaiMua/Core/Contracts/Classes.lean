module

public import GaiMua.Core.Bytes.Json
public import GaiMua.Core.Math.Finite
public import GaiMua.Core.Math.Site
public import GaiMua.Core.Kernel.LinAlg

/-!
# Bounded and heuristic contracts: the class envelopes and the checkers (D31, M2.5-6)

The engine ring (R2) runs the search of a bounded (`ALG-B`) or heuristic (`ALG-H`) contract; this module, in ring
R1, decides what may be returned.

**The class envelopes (the frozen class profiles).** A bounded result carries its explicit bound, its residual, its
precision record, its assumptions and the non-promotion ceiling, and is refused without a bound
(`F-ALG-BOUND-ABSENT`, `[GM-ALG-002]`). A heuristic result is a list of source-attributed candidates with scores and
a non-empty search trace, under a declared budget (`F-ALG-TERMINATION-ABSENT`), for an independent checker, and is
never recorded as a proof or as evidence (`[GM-ALG-003]`). Both are sealed at status `R` (`sealed_status`).

**The negative controls.** Each contract refuses the prohibited conclusion its frozen ledger names, with the code of
its chapter's failure family (`refuseClaim`).

**The checkers.** Each contract's candidates are checked here before they are returned: a shrink reproduces the
failure (ALG-011), a differential squares to zero (ALG-053), a motif's support is recounted on the corpus (ALG-095),
a retrieved theorem has the goal's head (ALG-113), a bridge plan is a path of sourced bridges without repetition
(ALG-049), a repair keeps the target (ALG-116), a candidate proof is not self-certified (ALG-114), a similarity is
recomputed and returned with its equivalence obligations (ALG-119), a strategy graph names its missing bridges
(ALG-125), a valuation envelope follows the propagation rules (ALG-063).
-/

@[expose] public section

namespace GaiMua.Contracts.Classes

open Finite

/-! ## The class envelopes -/

/-- `[GM-ALG-002]`, `[GM-ALG-123]`: the bounded envelope. -/
@[gaimua_req "GM-ALG-002" "GM-ALG-123"]
def bounded (contract : String) (bound : Nat) (value residual : Json) (precision : String)
    (assumptions : List String) : R (List (String × Json)) := do
  need (bound > 0) "F-ALG-BOUND-ABSENT" s!"{contract}: a bounded contract runs only within an explicit bound"
  pure [("contract", .str contract), ("class", .str "ALG-B"), ("value", value), ("bound", .int bound),
    ("residual", residual), ("precision", .str precision), ("assumptions", .arr (assumptions.map .str)),
    ("non_promotion_ceiling", .str "R"), ("status", .str "R"),
    ("reading", .str "finite, truncated or precision-bounded survival never implies an unrestricted theorem")]

/-- A candidate: its value, its score and its source. -/
structure Candidate where
  value : Json
  score : Rat
  source : String

def candJ (c : Candidate) : Json :=
  .obj [("candidate", c.value), ("score", .arr [.int c.score.num, .int c.score.den]), ("source", .str c.source)]

/-- `[GM-ALG-003]`, `[GM-ALG-123]`: the heuristic envelope. -/
@[gaimua_req "GM-ALG-003" "GM-ALG-123"]
def heuristic (contract : String) (budget : Nat) (cands : List Candidate) (trace : List String) :
    R (List (String × Json)) := do
  need (budget > 0) "F-ALG-TERMINATION-ABSENT" s!"{contract}: a heuristic contract runs only under a declared budget"
  need (cands.all (!·.source.isEmpty)) "F-ALG-EVIDENCE-ABSENT" s!"{contract}: every candidate is source-attributed"
  pure [("contract", .str contract), ("class", .str "ALG-H"),
    ("result", .str (if cands.isEmpty then "NoCandidate" else "Candidates")),
    ("candidates", .arr (cands.map candJ)), ("budget", .int budget),
    ("search_trace", .arr ((if trace.isEmpty then ["search"] else trace).map .str)),
    ("checker", .str "independent: each candidate is returned only after the checker of ring R1 accepted it"),
    ("status", .str "R"),
    ("reading", .str "ranking, search exhaustion, model agreement and score are not mathematical evidence")]

/-- **Both envelopes are sealed at status `R`, and a bounded one keeps its bound.** -/
@[gaimua_req "GM-ALG-002" "GM-ALG-003"]
theorem sealed_status (c : String) (b : Nat) (v r : Json) (p : String) (a : List String) (cs : List Candidate)
    (t : List String) :
    (∀ o, bounded c b v r p a = .ok o → o.lookup "status" = some (.str "R") ∧ o.lookup "bound" = some (.int b)) ∧
    (∀ o, heuristic c b cs t = .ok o → o.lookup "status" = some (.str "R")) := by
  refine ⟨fun o h => ?_, fun o h => ?_⟩
  · unfold bounded at h
    obtain ⟨-, h⟩ := need_bind_ok h
    cases h
    exact ⟨rfl, rfl⟩
  · unfold heuristic at h
    obtain ⟨-, h⟩ := need_bind_ok h
    obtain ⟨-, h⟩ := need_bind_ok h
    cases h
    rfl

/-- The negative control of a contract: the prohibited conclusion, with its code and the reason. -/
def refuseClaim (claim : Option String) (prohibited : List (String × String × String)) : R Unit :=
  match claim with
  | none => .ok ()
  | some c =>
    match prohibited.find? (·.1 == c) with
    | some (_, code, why) => .error (code, why)
    | none => .ok ()

theorem refuseClaim_ok (c : String) (ps : List (String × String × String)) (h : refuseClaim (some c) ps = .ok ()) :
    ∀ p ∈ ps, p.1 ≠ c := by
  intro p hp e
  simp only [refuseClaim] at h
  split at h
  · cases h
  · rename_i hn
    exact absurd (List.find?_eq_none.mp hn p hp) (by simp [e])

/-! ## ALG-011: a shrink reproduces the failure -/

/-- `[GM-ALG-030]`: a minimised artifact is returned only when it is smaller and fails with the same code. -/
@[gaimua_req "GM-ALG-030"]
def acceptShrink (origCode minCode : Option String) (origSize minSize : Nat) : R Unit := do
  need origCode.isSome "F-KFC-SHRINK-BROKEN" "the original artifact does not fail; there is nothing to minimise"
  need (minCode == origCode) "F-KFC-SHRINK-BROKEN" "the smaller artifact no longer fails with the original code"
  need (minSize < origSize) "F-KFC-SHRINK-BROKEN" "no improvement: the minimised artifact is not smaller"

theorem acceptShrink_sound (a b : Option String) (m n : Nat) (h : acceptShrink a b m n = .ok ()) :
    a.isSome = true ∧ b = a ∧ n < m := by
  unfold acceptShrink at h
  obtain ⟨h1, h⟩ := need_bind_ok h
  obtain ⟨h2, h⟩ := need_bind_ok h
  have h3 := need_ok h
  simp only [beq_iff_eq, decide_eq_true_eq] at h2 h3
  exact ⟨h1, h2, h3⟩

/-! ## ALG-053: a differential squares to zero -/

abbrev IMat := List (List Int)

def imul (B A : IMat) : IMat :=
  B.map fun r => (List.range ((A.head?.map List.length).getD 0)).map fun j =>
    (r.zip (A.map (·.getD j 0))).foldl (fun s (x, y) => s + x * y) 0

def shapeOk (A : IMat) (rows cols : Nat) : Bool := A.length == rows && A.all (·.length == cols)
def izero (A : IMat) : Bool := A.all (·.all (· == 0))

/-- `[GM-ALG-077]`: a differential candidate `d_in : E_a → E_b`, `d_out : E_b → E_c` (matrices `b × a`, `c × b`) is
returned only when it has the declared shape, is non-zero, and composes to zero exactly. -/
@[gaimua_req "GM-ALG-077"]
def checkDifferential (a b c : Nat) (dIn dOut : IMat) : Bool :=
  shapeOk dIn b a && shapeOk dOut c b && !izero dIn && izero (imul dOut dIn)

/-! ## ALG-095: a motif's support, recounted -/

def occursAt (doc motif : List String) (i : Nat) : Bool := (doc.drop i).take motif.length == motif

def occurrences (corpus : List (String × List String)) (motif : List String) : List (String × Nat) :=
  corpus.flatMap fun (id, doc) => ((List.range doc.length).filter (occursAt doc motif)).map (id, ·)

/-- The support of a motif: the number of documents it occurs in. -/
def support (corpus : List (String × List String)) (motif : List String) : Nat :=
  (corpus.filter fun (_, doc) => (List.range doc.length).any (occursAt doc motif)).length

/-- ALG-095: a motif is returned with its spans; each span is a real occurrence, the documents of the spans are the
claimed support, and that support is the one recounted on the corpus (so no occurrence is hidden or invented). -/
def checkMotif (corpus : List (String × List String)) (motif : List String) (spans : List (String × Nat))
    (claimed : Nat) : Bool :=
  !motif.isEmpty && !spans.isEmpty &&
    spans.all (fun (id, i) => (corpus.lookup id).any fun doc => occursAt doc motif i) &&
    (spans.map (·.1)).eraseDups.length == claimed && support corpus motif == claimed

/-! ## ALG-113: a retrieved theorem has the goal's head -/

structure Card where
  name : String
  head : String
  hyps : List String
  source : String

/-- ALG-113: the exact type filter — the conclusion head is the goal's, the source is recorded. -/
def checkRetrieved (goalHead : String) (c : Card) : Bool := c.head == goalHead && !c.source.isEmpty

/-! ## ALG-049: a bridge plan -/

structure Bridge where
  src : String
  tgt : String
  theorem_ : String
  source : String
  hyps : List String
  strength : String

/-- ALG-049: consecutive bridges meet, every bridge has a source, and no object is visited twice. -/
def checkPlan (from_ to : String) (plan : List Bridge) : Bool :=
  !plan.isEmpty && (plan.head?.map (·.src)) == some from_ && (plan.getLast?.map (·.tgt)) == some to &&
    (plan.zip plan.tail).all (fun (a, b) => a.tgt == b.src) && plan.all (!·.source.isEmpty) &&
    decide (from_ :: plan.map (·.tgt)).Nodup

/-! ## ALG-114 and ALG-116: candidates, not receipts; the target stays -/

/-- `[GM-ALG-124]`: a proof candidate is returned for external certification; the searcher issues no receipt. -/
@[gaimua_req "GM-ALG-124"]
def noSelfCertification (issueReceipt : Bool) : R Unit :=
  need (!issueReceipt) "F-DER-SELF-CERTIFIED"
    "a searcher returns a candidate; only an external adapter issues a proof receipt"

/-- `[GM-ALG-125]`: a repair is attempted only against the unchanged target. -/
@[gaimua_req "GM-ALG-125"]
def targetLocked (lockedHash statementHash : String) : R Unit :=
  need (lockedHash == statementHash) "F-DER-TARGET-MOVED"
    "the statement differs from the locked target: a repair against another (possibly easier) target is refused"

theorem targetLocked_sound (a b : String) (h : targetLocked a b = .ok ()) : a = b := by
  simpa [targetLocked] using need_ok h

/-! ## ALG-119: similarity, with the obligations of equivalence -/

def jaccard (a b : List String) : Rat :=
  let u := (a ++ b).eraseDups
  if u.isEmpty then 0 else ((a.eraseDups.filter b.contains).length : Rat) / u.length

/-- `[GM-ALG-128]`: the similarity and the obligations an equivalence claim would incur, never the equivalence. -/
@[gaimua_req "GM-ALG-128"]
def similarity (candidate other : String) (a b : List String) : Rat × List String :=
  (jaccard a b, [s!"prove {candidate} implies {other}", s!"prove {other} implies {candidate}",
    s!"align the ambient worlds and hypotheses of {candidate} and {other}"])

/-! ## ALG-125: a strategy graph with its missing bridges -/

/-- `[GM-ALG-134]`: backward chaining from the goal through the library, to `depth`; the hypotheses no theorem
concludes are the missing bridges. -/
@[gaimua_req "GM-ALG-134"]
def strategy (lib : List Card) : Nat → List String → List (String × String) × List String
  | 0, goals => ([], goals)
  | fuel + 1, goals => goals.foldl (fun (es, miss) g =>
      match lib.filter (·.head == g) with
      | [] => (es, if miss.contains g then miss else miss ++ [g])
      | ts =>
        let (es', miss') := strategy lib fuel (ts.flatMap (·.hyps))
        (es ++ ts.map (fun t => (g, t.name)) ++ es', miss'.foldl (fun m x => if m.contains x then m else m ++ [x]) miss))
    ([], [])

/-! ## ALG-063: the valuation envelope -/

/-- A valuation expression over `ℚ_p`: inputs with a lower bound on the valuation and an absolute precision. -/
inductive VExpr where
  | input (lower prec : Int)
  | add (a b : VExpr)
  | mul (a b : VExpr)
  | neg (a : VExpr)

/-- The propagation rules: `v(x + y) ≥ min(v x, v y)`, `v(x y) = v x + v y`, `v(−x) = v x`; the absolute precision
of a sum is the minimum, of a product `min(prec x + v y, prec y + v x)`. Returns `(lower bound, precision)`. -/
def propagate : VExpr → Int × Int
  | .input l p => (l, p)
  | .add a b => let (la, pa) := propagate a; let (lb, pb) := propagate b; (min la lb, min pa pb)
  | .mul a b => let (la, pa) := propagate a; let (lb, pb) := propagate b; (la + lb, min (pa + lb) (pb + la))
  | .neg a => propagate a

/-- `[GM-ALG-083]`: a valuation result is the certified envelope, and a lower bound beyond the precision is
refused as overflow. -/
@[gaimua_req "GM-ALG-083"]
def envelope (e : VExpr) (pointEstimate : Bool) : R (Int × Int) := do
  need (!pointEstimate) "F-HAP-POINT-ESTIMATE" "a valuation result is the propagated envelope, never a point estimate"
  let (l, p) := propagate e
  need (l ≤ p) "F-HAP-PRECISION-ABSENT"
    s!"lost precision: the valuation bound {l} exceeds the absolute precision {p}; the value is indistinguishable from zero"
  pure (l, p)

end GaiMua.Contracts.Classes
