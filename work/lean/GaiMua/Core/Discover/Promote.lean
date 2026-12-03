module

public import GaiMua.Core.Universe.Boundary
public import GaiMua.Core.Discover.Corr
public import GaiMua.Core.Evolution.Reward
public import GaiMua.Core.Evolution.Inert
public import GaiMua.Core.Language.Cycle

/-!
# The invention loop's judgments: novelty, the promotion gate, rollback and lineage, the conjecture order, the forge

M4-6 (M4-PLAN §1.5, §1.6, §1.12, §1.13 C4; `[GM-TGD-007]`–`[GM-TGD-010]`). Everything the invention loop decides
about its own products is decided here, in ring R1; the Python loop only proposes.

* **Algebraic in a world** (`AlgebraicIn`, `algebraicIn`): the predicate a forged operator's documented statement is
  about, so that its fidelity certificate (Problem 5) names a constant of the library.
* **Novelty levels** (`[GM-TGD-007]`): a level of N0–N7 is kept only with the evidence §1.12 lists (`supported`),
  an unsupported claim is lowered (`assess`, `assess_sound`), a published level must be kept (`claim`), and external
  novelty is only ever status Q.
* **The promotion gate** (`[GM-TGD-008]`): in order — an untrusted target (`GaiMua.Inert.target`), the kernel's
  receipt of the obligation, the world admission, the support, the novelty vector, the reward record in canonical
  order, robust non-domination by every admitted competitor on the policy's required coordinates (V6-019), never a
  scalar; and the exact registry head the candidate was computed against (`gate`, `gate_sound`).
* **Rollback and lineage** (`[GM-TGD-008]`): the registry is an append-only log; a promotion binds its predecessor
  head and parents earlier in the log, a rollback restores the predecessor by appending (`promote`, `rollback`,
  `rollback_restores`, `appends`), and lineage is acyclic by the rank witness of Chapter 55 (`lineage_acyclic`).
* **The conjecture order** (`[GM-TGD-009]`): survival, kernel-checked conditional efficacy, target relevance
  propagated back over the implication graph, unity, depth, novelty, simplicity, compared lexicographically
  (`before`, `sort`, `sort_perm`, `survival_first`); an investigation order, never a status.
* **The forge's language package** (`[GM-TGD-010]`): definition, notation, documentation, and a fidelity certificate
  whose seal is the seal of the kernel receipt; a name carries no meaning (`package`).

The registry this gate writes is an untrusted module: a promoted operator changes which candidates the generation
search proposes, never a status, and every candidate it proposes is judged by the kernel.
-/

@[expose] public section

namespace GaiMua.Discover

/-- A correspondence is algebraic in a world when it is algebraic under every theory of algebraic cycles of it. -/
def AlgebraicIn (w : KWorld) (c : CTerm) : Prop := ∀ A : Algebraicity w, A.algC (evalC w c)

/-- Every correspondence of the language is algebraic in its world. -/
theorem algebraicIn (w : KWorld) (c : CTerm) : AlgebraicIn w c := fun A => term_algebraic A c

end GaiMua.Discover

namespace GaiMua.Discover.Promote

open Check Identity Universe

/-! ## Novelty levels (§1.12) -/

inductive Level where
  | n0 | n1 | n2 | n3 | n4 | n5 | n6 | n7
  deriving DecidableEq, Repr

def Level.idx : Level → Nat
  | .n0 => 0 | .n1 => 1 | .n2 => 2 | .n3 => 3 | .n4 => 4 | .n5 => 5 | .n6 => 6 | .n7 => 7

def Level.ofName? : String → Option Level
  | "N0" => some .n0 | "N1" => some .n1 | "N2" => some .n2 | "N3" => some .n3
  | "N4" => some .n4 | "N5" => some .n5 | "N6" => some .n6 | "N7" => some .n7
  | _ => none

def Level.name : Level → String
  | .n0 => "N0" | .n1 => "N1" | .n2 => "N2" | .n3 => "N3" | .n4 => "N4" | .n5 => "N5" | .n6 => "N6" | .n7 => "N7"

/-- The evidence of §1.12, field by field. Digests are 64 hexadecimal characters. -/
structure Evidence where
  valueKey : String := ""
  equivalence : Bool := false
  term : String := ""
  removedObstruction : String := ""
  template : String := ""
  worlds : Nat := 0
  preservation : String := ""
  admission : Bool := false
  languageGap : String := ""
  acceptance : Bool := false
  structureKw : String := ""
  model : Bool := false
  raiseKind : String := ""
  descentCompatible : Bool := false
  instances : Nat := 0
  transport : String := ""
  newJudgment : Bool := false
  soundness : String := ""
  uses : Nat := 0
  deriving Repr

def isDigest (s : String) : Bool := s.length == 64

def raiseKinds : List String := ["categorical", "relative", "dimension", "uniform"]

/-- Whether the evidence supports a level. -/
def supported (ev : Evidence) : Level → Bool
  | .n0 => !ev.valueKey.isEmpty || ev.equivalence
  | .n1 => !ev.term.isEmpty && isDigest ev.removedObstruction
  | .n2 => !ev.template.isEmpty && decide (2 ≤ ev.worlds) && !ev.preservation.isEmpty && ev.admission
  | .n3 => isDigest ev.languageGap && ev.acceptance
  | .n4 => ["structure", "inductive", "class"].contains ev.structureKw && ev.admission && ev.model
  | .n5 => raiseKinds.contains ev.raiseKind && ev.descentCompatible
  | .n6 => decide (2 ≤ ev.instances) && !ev.transport.isEmpty && ev.newJudgment
  | .n7 => !ev.soundness.isEmpty && decide (2 ≤ ev.uses)

/-- The claimed levels the evidence keeps: an unsupported claim is lowered to what is supported. -/
def assess (ev : Evidence) (claimed : List Level) : List Level := claimed.filter (supported ev)

/-- **Only evidenced levels survive.** -/
@[gaimua_req "GM-TGD-007"]
theorem assess_sound {ev : Evidence} {c : List Level} {l : Level} (h : l ∈ assess ev c) : supported ev l = true :=
  (List.mem_filter.mp h).2

/-- The highest kept level. -/
def top (ls : List Level) : Option Level :=
  ls.foldl (fun b l => match b with | none => some l | some m => if m.idx < l.idx then some l else some m) none

/-- `[GM-TGD-007]`: a published novelty claim. `external` is the external status: empty or `Q`, nothing else. -/
@[gaimua_req "GM-TGD-007"]
def claim (ev : Evidence) (claimed published : List Level) (external : String) : J (List Level) := do
  req (published.all (assess ev claimed).contains) "F-TGD-NOVELTY-UNSUPPORTED" "levels"
    "a published level has the evidence §1.12 lists; an unsupported claim is lowered to the highest supported level"
  req (external.isEmpty || external == "Q") "F-NOV-PROHIBITED-PUBLICATION" "external"
    "novelty in the literature is status Q until online checking and the author's review"
  pure (assess ev claimed)

/-- **A published level is evidenced.** -/
@[gaimua_req "GM-TGD-007"]
theorem claim_sound {ev : Evidence} {c p : List Level} {x : String} {r : List Level} (h : claim ev c p x = .ok r) :
    ∀ l ∈ p, supported ev l = true := by
  obtain ⟨h1, -⟩ := req_bind_ok h
  intro l hl
  simp only [List.all_eq_true, List.contains_iff_mem] at h1
  exact assess_sound (h1 l hl)

/-! ## The promotion gate -/

open GaiMua.Reward in
/-- A reward record as a function of the coordinate; an absent coordinate is unknown, never zero. -/
def valueOf (r : List (Coord × Value)) (c : Coord) : Value := (r.lookup c).getD (.unknown "absent")

open GaiMua.Reward in
/-- Whether some competitor robustly dominates the candidate on the required coordinates. -/
def dominated (rq : List Coord) (cand : List (Coord × Value)) (comps : List (List (Coord × Value))) : Bool :=
  comps.any fun c => dominates rq (valueOf c) (valueOf cand) == .dominates

def minWorlds : String → Nat
  | "operator" => 2
  | _ => 1

def kinds : List String := ["operator", "stand-in", "lemma", "remedy", "skeleton-family"]

/-- The promotion request of an invented object. -/
structure Request where
  kind : String
  target : String
  obligation : String
  admitted : Bool
  worlds : Nat
  claimed : List Level
  published : List Level
  reward : List (GaiMua.Reward.Coord × GaiMua.Reward.Value)
  head : String
  predecessor : String

open GaiMua.Reward in
/-- `[GM-TGD-008]`: the promotion gate, its hard gates in order, then the reward constitution. `trusted` is the
trusted set; `rq` the required coordinates of the preference policy fixed before evaluation; `comps` the reward
records of the admitted competitors of the same kind. The result is the kept novelty vector. -/
@[gaimua_req "GM-TGD-008"]
def gate (trusted : List String) (rq : List Coord) (ev : Evidence) (comps : List (List (Coord × Value)))
    (r : Request) : J (List Level) := do
  req (kinds.contains r.kind) "F-TGD-PROMOTION-UNGATED" "kind" "an operator, stand-in, lemma, remedy or skeleton family"
  GaiMua.Inert.target r.target trusted
  req (r.obligation == "Success") "F-GAT-EVIDENCE-ABSENT" "obligation" "the kernel's receipt of the obligation"
  req r.admitted "F-GAT-EVIDENCE-ABSENT" "admission" "the world admission of the definition and its theorem"
  req (decide (minWorlds r.kind ≤ r.worlds)) "F-GAT-EVIDENCE-ABSENT" "support" "an operator generalizes receipts of two worlds"
  let kept ← claim ev r.claimed r.published ""
  let _ ← evaluate true r.reward
  req (!dominated rq r.reward comps) "F-TGD-PROMOTION-DOMINATED" "front"
    "a candidate robustly dominated by an admitted competitor is not promoted; no scalar overrides the comparison"
  req (r.head == r.predecessor) "F-PRO-FRONTIER-CONFLICT" "predecessor" "the candidate was computed against the current head"
  pure kept

open GaiMua.Reward in
/-- **What the gate guarantees.** An accepted request targets an untrusted module, carries the kernel's receipt, is
dominated by no competitor, publishes only evidenced levels, and was computed against the current head. -/
@[gaimua_req "GM-TGD-008"]
theorem gate_sound {tr : List String} {rq : List Coord} {ev : Evidence} {cs : List (List (Coord × Value))}
    {r : Request} {k : List Level} (h : gate tr rq ev cs r = .ok k) :
    r.target ∉ GaiMua.Evolution.roots ∧ r.target ∉ tr ∧ r.obligation = "Success" ∧
    (∀ c ∈ cs, dominates rq (valueOf c) (valueOf r.reward) ≠ .dominates) ∧
    (∀ l ∈ r.published, supported ev l = true) ∧ r.head = r.predecessor := by
  unfold gate at h
  obtain ⟨-, h⟩ := req_bind_ok h
  cases ht : GaiMua.Inert.target r.target tr with
  | error e => rw [ht] at h; cases h
  | ok u =>
    rw [ht] at h
    obtain ⟨hr, htr⟩ := GaiMua.Inert.evolution_untrusted ht
    obtain ⟨h3, h⟩ := req_bind_ok h
    obtain ⟨-, h⟩ := req_bind_ok h
    obtain ⟨-, h⟩ := req_bind_ok h
    cases hc : claim ev r.claimed r.published "" with
    | error e => rw [hc] at h; cases h
    | ok kept =>
      rw [hc] at h
      have hp := claim_sound hc
      cases he : evaluate true r.reward with
      | error e => rw [he] at h; cases h
      | ok _ =>
        rw [he] at h
        obtain ⟨h7, h⟩ := req_bind_ok h
        obtain ⟨h8, -⟩ := req_bind_ok h
        refine ⟨hr, htr, by simpa using h3, ?_, hp, by simpa using h8⟩
        intro c hc' hd
        simp only [dominated, Bool.not_eq_true', List.any_eq_false] at h7
        exact absurd (by simp [hd]) (h7 c hc')

/-! ## Rollback and lineage: an append-only registry -/

inductive Event where
  | promote (id : String) (parents : List String) (predecessor : String)
  | rollback (id : String) (to : String)
  deriving DecidableEq, Repr

def genesis : String := "genesis"

/-- The active head: the last promotion, or the predecessor a rollback restored. -/
def head (log : List Event) : String :=
  log.foldl (fun _ e => match e with | .promote id _ _ => id | .rollback _ to => to) genesis

def ids (log : List Event) : List String :=
  log.filterMap fun | .promote id _ _ => some id | _ => none

def predecessorOf (log : List Event) (id : String) : Option String :=
  log.findSome? fun | .promote i _ p => if i == id then some p else none | _ => none

/-- `[GM-TGD-008]`: a promotion appended to the registry. -/
@[gaimua_req "GM-TGD-008"]
def promote (log : List Event) (id : String) (parents : List String) (predecessor : String) : J (List Event) := do
  req (head log == predecessor) "F-PRO-FRONTIER-CONFLICT" "predecessor" "a promotion binds the exact current head"
  req (!(ids log).contains id && id != genesis) "F-TGD-LINEAGE-CYCLE" "id" "an entry is new"
  req (parents.all (ids log).contains) "F-TGD-LINEAGE-CYCLE" "parents" "parents are earlier entries of the registry"
  pure (log ++ [.promote id parents predecessor])

/-- `[GM-TGD-008]`: a rollback of the head, appended; the history stays. -/
@[gaimua_req "GM-TGD-008"]
def rollback (log : List Event) (id : String) : J (List Event) := do
  req (head log == id) "F-PRO-FRONTIER-CONFLICT" "head" "only the active head rolls back"
  match predecessorOf log id with
  | some p => pure (log ++ [.rollback id p])
  | none => refuse "F-PRO-CONTAINMENT-AS-ROLLBACK" "predecessor" "a rollback restores a recorded predecessor"

theorem head_append (log : List Event) (e : Event) :
    head (log ++ [e]) = match e with | .promote id _ _ => id | .rollback _ to => to := by
  simp [head, List.foldl_append]

/-- **Append only.** A promotion or a rollback keeps the whole history as a prefix. -/
@[gaimua_req "GM-TGD-008"]
theorem appends {log r : List Event} {id : String} :
    (∀ {ps p}, promote log id ps p = .ok r → ∃ e, r = log ++ [e]) ∧ (rollback log id = .ok r → ∃ e, r = log ++ [e]) := by
  constructor
  · intro ps p h
    obtain ⟨-, h⟩ := req_bind_ok h
    obtain ⟨-, h⟩ := req_bind_ok h
    obtain ⟨-, h⟩ := req_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact ⟨_, h.symm⟩
  · intro h
    obtain ⟨-, h⟩ := req_bind_ok h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨_, h.symm⟩
    · cases h

/-- **Rollback restores the predecessor.** After a rollback the head is the predecessor the promotion recorded. -/
@[gaimua_req "GM-TGD-008"]
theorem rollback_restores {log r : List Event} {id : String} (h : rollback log id = .ok r) :
    ∃ p, predecessorOf log id = some p ∧ head r = p := by
  obtain ⟨-, h⟩ := req_bind_ok h
  split at h
  · rename_i p hp
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨p, hp, by simp [head_append]⟩
  · cases h

/-- The lineage edges (parent → child) and the rank of each entry (its position in the log). -/
def edges (log : List Event) : List Language.Cycle.JEdge :=
  log.flatMap fun | .promote id ps _ => ps.map fun p => ⟨p, id⟩ | _ => []

def rank (log : List Event) : List (String × Nat) :=
  (ids log).zipIdx

/-- `[GM-TGD-008]`: the lineage DAG, checked by the rank witness of Chapter 55. -/
@[gaimua_req "GM-TGD-008"]
def lineage (log : List Event) : J Unit :=
  req (Language.Cycle.rankWitness (rank log) (edges log)) "F-TGD-LINEAGE-CYCLE" "lineage"
    "every parent precedes its child in the registry; the lineage is a DAG"

/-- **The lineage is acyclic.** -/
@[gaimua_req "GM-TGD-008"]
theorem lineage_acyclic {log : List Event} (h : lineage log = .ok ()) (a : String) :
    ¬ Language.Cycle.Path (edges log) a a :=
  Language.Cycle.rank_acyclic (req_ok h) a

/-! ## The conjecture order (§1.13 C4) -/

/-- The seven coordinates of C4. `length` is the statement's description length: smaller is better. -/
structure Key where
  survived : Bool
  efficacy : Nat
  relevance : Nat
  unity : Nat
  depth : Nat
  novelty : Nat
  length : Nat
  deriving DecidableEq, Repr

def Key.coords (k : Key) : List Int :=
  [if k.survived then 1 else 0, k.efficacy, k.relevance, k.unity, k.depth, k.novelty, -(k.length : Int)]

def lexBefore : List Int → List Int → Bool
  | x :: xs, y :: ys => decide (y < x) || (x == y && lexBefore xs ys)
  | _, _ => false

theorem lexBefore_irrefl : ∀ l : List Int, lexBefore l l = false
  | [] => rfl
  | x :: xs => by simp [lexBefore, lexBefore_irrefl xs]

/-- `a` comes before `b` in the investigation order. -/
def before (a b : Key) : Bool := lexBefore a.coords b.coords

theorem before_irrefl (a : Key) : before a a = false := lexBefore_irrefl _

/-- **Survival first.** A surviving candidate comes before one that did not survive, whatever else it has. -/
@[gaimua_req "GM-TGD-009"]
theorem survival_first {a b : Key} (ha : a.survived = true) (hb : b.survived = false) : before a b = true := by
  simp [before, Key.coords, lexBefore, ha, hb]

def ins (x : String × Key) : List (String × Key) → List (String × Key)
  | [] => [x]
  | y :: ys => if before x.2 y.2 then x :: y :: ys else y :: ins x ys

def sort : List (String × Key) → List (String × Key)
  | [] => []
  | x :: xs => ins x (sort xs)

theorem ins_perm (x : String × Key) : ∀ l, (ins x l).Perm (x :: l)
  | [] => .refl _
  | y :: ys => by
    simp only [ins]
    split
    · exact .refl _
    · exact ((ins_perm x ys).cons y).trans (.swap x y ys)

/-- **The order ranks, it removes nothing.** The sorted list is a permutation of the candidates. -/
@[gaimua_req "GM-TGD-009"]
theorem sort_perm : ∀ l : List (String × Key), (sort l).Perm l
  | [] => .refl _
  | x :: xs => (ins_perm x (sort xs)).trans ((sort_perm xs).cons x)

/-- Kernel-checked conditional efficacy: the implications whose receipt is the kernel's `Success`. -/
def efficacy (impls : List (String × String)) : Nat := (impls.filter fun (_, o) => o == "Success").length

/-- Target relevance: the weights of the targets and conjectures reachable from `c` along implications `c ⇒ x`,
each counted once, the search bounded by the number of edges. -/
def relevance (es : List (String × String)) (weights : List (String × Nat)) (c : String) : Nat :=
  let reached := (Language.Cycle.reach es (es.length + 1) [c]).eraseDups.filter (· != c)
  (reached.map fun x => (weights.lookup x).getD 0).sum

/-- `[GM-TGD-009]`: the order of a conjecture portfolio. `counted` are the implications a key counts as efficacy:
every one must carry the kernel's receipt. -/
@[gaimua_req "GM-TGD-009"]
def order (reading : String) (counted : List (String × String)) (keys : List (String × Key)) :
    J (List (String × Key)) := do
  req (reading == "investigation") "F-CJG-FREQUENCY-AS-STATUS" "reading"
    "the value order is an investigation order; it changes no status and no proof field"
  req (counted.all fun (_, o) => o == "Success") "F-TGD-IMPLICATION-UNCHECKED" "efficacy"
    "conditional efficacy counts only implications the kernel checked under the candidate as hypothesis"
  pure (sort keys)

/-! ## The forge's language package (§1.5) -/

/-- `[GM-TGD-010]`: a language package forged for an adopted object. -/
@[gaimua_req "GM-TGD-010"]
def package (definition notationEntry documentation : Bool) (fidelitySeal receiptSeal : String)
    (meaningFromName : Bool) : J Unit := do
  req (definition && notationEntry && documentation) "F-TGD-PACKAGE-INCOMPLETE" "package"
    "a package carries its Lean definition, its notation and its documentation"
  req (isDigest fidelitySeal && fidelitySeal == receiptSeal) "F-TGD-FIDELITY-UNBOUND" "fidelity"
    "the documented statement has a fidelity certificate, and the kernel's receipt binds to its seal"
  req (!meaningFromName) "F-GML-NAME-AS-IDENTITY" "name" "naming produces no semantics"

/-! ## Controls (decided by the kernel) -/

def code {α : Type} : J α → String
  | .error r => r.code
  | .ok _ => ""

def value? {α : Type} : J α → Option α
  | .error _ => none
  | .ok a => some a

def d64 : String := "0000000000000000000000000000000000000000000000000000000000000000"

open GaiMua.Reward in
def rec8 (p : Rat) : List (Coord × Value) := canonical.map fun c => (c, if c == .proof then .exact p else .exact 0)

def req0 : Request :=
  ⟨"operator", "discover.operators", "Success", true, 2, [.n2, .n3], [.n2], rec8 1, "genesis", "genesis"⟩

def ev0 : Evidence := { template := "t", worlds := 2, preservation := "p", admission := true }

def log1 : List Event := [.promote "op1" [] "genesis"]

/-- Refusals and acceptances of the gate, the registry, the order and the package. -/
@[gaimua_req "GM-TGD-007" "GM-TGD-008" "GM-TGD-009" "GM-TGD-010"]
theorem controls :
    assess ev0 [.n2, .n3] = [.n2] ∧
    code (claim ev0 [.n3] [.n3] "") = "F-TGD-NOVELTY-UNSUPPORTED" ∧
    code (claim ev0 [.n2] [.n2] "new-in-literature") = "F-NOV-PROHIBITED-PUBLICATION" ∧
    value? (gate [] [.proof] ev0 [] req0) = some [.n2] ∧
    code (gate [] [.proof] ev0 [] { req0 with target := "signing" }) = "F-EVC-AUTHORITY-CONFUSED" ∧
    code (gate [] [.proof] ev0 [] { req0 with obligation := "Failure" }) = "F-GAT-EVIDENCE-ABSENT" ∧
    code (gate [] [.proof] ev0 [] { req0 with worlds := 1 }) = "F-GAT-EVIDENCE-ABSENT" ∧
    code (gate [] [.proof] ev0 [] { req0 with published := [.n3] }) = "F-TGD-NOVELTY-UNSUPPORTED" ∧
    code (gate [] [.proof] ev0 [rec8 2] req0) = "F-TGD-PROMOTION-DOMINATED" ∧
    code (gate [] [.proof] ev0 [] { req0 with predecessor := "op0" }) = "F-PRO-FRONTIER-CONFLICT" ∧
    code (gate [] [.proof] ev0 [] { req0 with reward := [] }) = "F-RWD-COORDINATE-FAILURE" ∧
    value? (promote [] "op1" [] "genesis") = some log1 ∧
    code (promote log1 "op2" ["op9"] "op1") = "F-TGD-LINEAGE-CYCLE" ∧
    code (promote log1 "op2" [] "genesis") = "F-PRO-FRONTIER-CONFLICT" ∧
    head (log1 ++ [.rollback "op1" "genesis"]) = "genesis" ∧
    value? (rollback log1 "op1") = some (log1 ++ [.rollback "op1" "genesis"]) ∧
    code (rollback log1 "op0") = "F-PRO-FRONTIER-CONFLICT" ∧
    code (lineage [.promote "a" ["b"] "genesis", .promote "b" [] "a"]) = "F-TGD-LINEAGE-CYCLE" ∧
    code (lineage [.promote "a" [] "genesis", .promote "b" ["a"] "a"]) = "" ∧
    code (order "status" [] []) = "F-CJG-FREQUENCY-AS-STATUS" ∧
    code (order "investigation" [("C ⇒ X", "Unknown")] []) = "F-TGD-IMPLICATION-UNCHECKED" ∧
    efficacy [("a", "Success"), ("b", "Unknown")] = 1 ∧
    relevance [("C", "X"), ("X", "T"), ("C", "T")] [("T", 5), ("X", 2)] "C" = 7 ∧
    code (package true true true d64 "" false) = "F-TGD-FIDELITY-UNBOUND" ∧
    code (package true false true d64 d64 false) = "F-TGD-PACKAGE-INCOMPLETE" ∧
    code (package true true true d64 d64 true) = "F-GML-NAME-AS-IDENTITY" ∧
    code (package true true true d64 d64 false) = "" := by decide +kernel

end GaiMua.Discover.Promote
