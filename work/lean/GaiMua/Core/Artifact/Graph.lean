module

public import GaiMua.Core.Artifact.Evidence

/-!
# Registries, dependency closure, staleness and Merkle provenance (Chapter 26)

Every graph judgment here is a **certificate check**: the untrusted engine computes an ordering, a cycle, a stale
set or a Merkle path, and the checker below verifies it, with a theorem saying what an accepted certificate proves.

* `acyclic_of_order` — a topological order accepted by `checkOrder` proves the authority graph has no cycle, so the
  authority graph is admitted (`[GM-ART-047]`);
* `cycle_of_witness` — a cycle accepted by `checkCycle` is a cycle, so the authority graph is refused;
* `stale_closed` — a stale set accepted by `checkStale` contains every artifact that depends, through any chain of
  recorded dependencies, on an invalidated one (`[GM-KER-028]`); clearing one dependant alone fails the check;
* `verifyInclusion`, `verifyConsistency` — RFC 9162 §2.1.3.2 and §2.1.4.2, over leaf identities the checker
  recomputes from canonical bytes, never over a producer-supplied digest (`[GM-ART-069]`).
-/

@[expose] public section

namespace GaiMua.Graph

open Check Identity World

abbrev Edge := String × String

/-- A path along edges: a chain of one or more edges. -/
inductive Path (edges : List Edge) : String → String → Prop
  | edge {a b : String} : (a, b) ∈ edges → Path edges a b
  | trans {a b c : String} : Path edges a b → Path edges b c → Path edges a c

/-! ## Acyclicity by certificate -/

def pos (order : List String) (x : String) : Nat := order.idxOf x

/-- A topological order: every edge goes from an earlier to a later node. -/
def checkOrder (edges : List Edge) (order : List String) : Bool :=
  edges.all fun e => order.contains e.1 && order.contains e.2 && decide (pos order e.1 < pos order e.2)

theorem path_increases (edges : List Edge) (order : List String) (h : checkOrder edges order = true) :
    ∀ a b, Path edges a b → pos order a < pos order b := by
  intro a b hp
  induction hp with
  | edge he =>
    have := List.all_eq_true.mp h _ he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

/-- An accepted topological order proves the graph has no cycle. -/
@[gaimua_req "GM-ART-047"]
theorem acyclic_of_order (edges : List Edge) (order : List String) (h : checkOrder edges order = true) :
    ∀ a, ¬ Path edges a a := fun a hp => Nat.lt_irrefl _ (path_increases edges order h a a hp)

/-- A chain of edges through the listed nodes. -/
def chain (edges : List Edge) : List String → Bool
  | a :: b :: rest => edges.contains (a, b) && chain edges (b :: rest)
  | _ => true

theorem chain_path (edges : List Edge) : ∀ (l : List String) (a z : String),
    chain edges (a :: (l ++ [z])) = true → Path edges a z := by
  intro l
  induction l with
  | nil =>
    intro a z h
    simp only [List.nil_append, chain, Bool.and_eq_true, List.contains_iff_mem] at h
    exact Path.edge h.1
  | cons b l ih =>
    intro a z h
    simp only [List.cons_append, chain, Bool.and_eq_true, List.contains_iff_mem] at h
    exact Path.trans (Path.edge h.1) (ih b z (by simpa [List.cons_append] using h.2))

/-- A cycle witness: `c₀ → c₁ → … → cₖ → c₀`. -/
def checkCycle (edges : List Edge) (cyc : List String) : Bool :=
  match cyc with
  | [] => false
  | c :: rest => chain edges (c :: (rest ++ [c]))

/-- An accepted cycle witness is a cycle. -/
@[gaimua_req "GM-ART-047"]
theorem cycle_of_witness (edges : List Edge) (cyc : List String) (h : checkCycle edges cyc = true) :
    ∃ a, Path edges a a := by
  cases cyc with
  | nil => cases h
  | cons c rest => exact ⟨c, chain_path edges rest c c h⟩

/-- The judgment on an authority graph: an order proves acyclicity (admitted), a cycle refutes it (refused); a
certificate of neither kind leaves the question undecided. -/
@[gaimua_req "GM-ART-047"]
def judgeAuthorityGraph (edges : List Edge) (order : Option (List String)) (cycle : Option (List String)) : J Unit :=
  match order, cycle with
  | some o, _ =>
    if checkOrder edges o then .ok ()
    else refuse "F-REG-AUTHORITY-CYCLE" "order" "the order offered is not a topological order of the authority graph"
  | none, some c =>
    if checkCycle edges c then refuse "F-REG-AUTHORITY-CYCLE" "authority_edges" s!"the authority graph has a cycle {c}"
    else refuse "F-REG-AUTHORITY-CYCLE" "cycle" "the cycle offered is not a cycle"
  | none, none => refuse "F-REG-AUTHORITY-CYCLE" "certificate" "no certificate of acyclicity was offered"

theorem judgeAuthorityGraph_ok (edges : List Edge) (o c : Option (List String))
    (h : judgeAuthorityGraph edges o c = .ok ()) : ∀ a, ¬ Path edges a a := by
  cases o with
  | some ord =>
    simp only [judgeAuthorityGraph] at h
    split at h
    · rename_i hc; exact acyclic_of_order edges ord hc
    · cases h
  | none =>
    cases c with
    | some cy =>
      simp only [judgeAuthorityGraph] at h
      split at h <;> cases h
    | none => cases h

/-! ## Staleness by certificate (`[GM-KER-028]`, `[GM-ART-048]`) -/

/-- `x` depends on a seed through a chain of dependency edges `(dependent, dependency)`. -/
inductive DependsOn (edges : List Edge) (seeds : List String) : String → Prop
  | seed {s : String} : s ∈ seeds → DependsOn edges seeds s
  | step {x y : String} : (x, y) ∈ edges → DependsOn edges seeds y → DependsOn edges seeds x

/-- A stale set: it contains the invalidated seeds and is closed under "depends on". -/
def checkStale (edges : List Edge) (seeds stale : List String) : Bool :=
  seeds.all (stale.contains ·) && edges.all fun e => !stale.contains e.2 || stale.contains e.1

/-- An accepted stale set contains every artifact depending, through any chain, on an invalidated one. -/
@[gaimua_req "GM-KER-028" "GM-ART-048"]
theorem stale_closed (edges : List Edge) (seeds stale : List String) (h : checkStale edges seeds stale = true) :
    ∀ x, DependsOn edges seeds x → x ∈ stale := by
  simp only [checkStale, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨hs, he⟩ := h
  intro x hx
  induction hx with
  | seed hm => exact hs _ hm
  | step hxy _ ih =>
    rcases he _ hxy with h1 | h1
    · exact absurd ih (by simpa using h1)
    · simpa using h1

@[gaimua_req "GM-KER-028" "GM-ART-048"]
def judgeStale (edges : List Edge) (seeds stale : List String) : J Unit :=
  if checkStale edges seeds stale then .ok ()
  else refuse "F-REG-STALE-AS-INVALID" "stale_set"
    "staleness is propagated over the whole recorded closure; a dependant cannot be cleared alone"

/-- The state of a result at an epoch: a revoked dependency quarantines, a superseded one makes it stale; neither
makes it invalid (`[GM-ART-048]`). -/
@[gaimua_req "GM-ART-048"]
def resultState (revoked superseded : Bool) : String :=
  if revoked then "quarantined" else if superseded then "stale" else "current"

/-- A result's state at an epoch is current, stale or quarantined, never invalid. -/
@[gaimua_req "GM-ART-048"]
theorem result_never_invalid (r s : Bool) : resultState r s ≠ "invalid" := by
  cases r <;> cases s <;> decide

/-! ## Registry judgments (§26.1–§26.7) -/

@[gaimua_req "GM-ART-042"]
def judgeManifest (m : Json) : J Unit := check Shapes.registryManifest m

/-- A delta carries its kind and compatibility judgment; a revocation is never recorded as a supersession
(`[GM-ART-044]`). -/
@[gaimua_req "GM-ART-044"]
def judgeDelta (d : Json) : J Unit := do
  check Shapes.registryDelta d
  if d.getStr? "kind" == some "Supersession" && isTrue d "revokes" then
    refuse "F-REG-REVOCATION-AS-SUPERSESSION" "kind" "a revocation is not a supersession"

/-- A conflict is resolved only by a recorded judgment (`[GM-ART-043]`, `[GM-ART-045]`). -/
@[gaimua_req "GM-ART-043" "GM-ART-045"]
def resolveConflict (judgmentRef : Option String) : J Unit :=
  match judgmentRef with
  | some r => if r.isEmpty then refuse "F-REG-JUDGMENT-ABSENT" "judgment_ref" "a conflict is resolved by a recorded judgment"
      else .ok ()
  | none => refuse "F-REG-JUDGMENT-ABSENT" "judgment_ref" "a conflict is resolved by a recorded judgment"

/-- No dependency on a quarantined key until its conflict is resolved (`[GM-ART-045]`). -/
@[gaimua_req "GM-ART-045"]
def dependOn (key : String) (quarantined : List String) : J Unit :=
  if quarantined.contains key then refuse "F-REG-QUARANTINE-BYPASSED" "dependency" s!"the key {key} is quarantined"
  else .ok ()

/-- A closure with unresolved references is never complete (`[GM-ART-046]`). -/
@[gaimua_req "GM-ART-046"]
def judgeDependencyClosure (c : Json) (claimedComplete : Bool) : J Unit := do
  check Shapes.dependencyClosure c
  if claimedComplete && !((c.getArr? "unresolved_refs").getD []).isEmpty then
    refuse "F-REG-CLOSURE-INCOMPLETE-AS-COMPLETE" "unresolved_refs" "a closure with unresolved references is incomplete"

/-- A citation of a registry or vector set names its epoch and snapshot digest (`[GM-ART-070]`). -/
@[gaimua_req "GM-ART-070"]
def judgeSnapshotCitation (c : Json) : J Unit :=
  if (c.getStr? "epoch").isSome && ((c.getStr? "snapshot_digest").map isDigest).getD false then .ok ()
  else refuse "F-REG-SNAPSHOT-UNNAMED" "snapshot_digest" "a citation names the epoch and the snapshot digest read"

/-- A contradiction is typed: common world, compatible hypotheses, intersecting scopes, and neither a quotation nor
a translated negation (`[GM-ART-071]`). -/
@[gaimua_req "GM-ART-071"]
def judgeContradiction (c : Json) : J Unit := do
  check Shapes.contradiction c
  if !isTrue c "hypotheses_compatible" || ((c.getArr? "scope_intersection").getD []).isEmpty ||
      c.getStr? "opposition_kind" == some "quotation" || c.getStr? "opposition_kind" == some "translated-negation" then
    refuse "F-REG-CONTRADICTION-UNTYPED" "opposition_kind"
      "no contradiction across disjoint scopes, incompatible hypotheses, a quotation or a translated negation"

/-! ## Merkle provenance (RFC 9162, `[GM-ART-069]`) -/

def leafHash (canonical : ByteArray) : ByteArray := Sha256.hash ((ByteArray.empty.push 0x00) ++ canonical)
def nodeHash (l r : ByteArray) : ByteArray := Sha256.hash ((ByteArray.empty.push 0x01) ++ l ++ r)

def lsb (n : Nat) : Bool := n % 2 == 1

/-- Right-shift both until `fn` has its low bit set or is zero (at most 64 steps). -/
def shiftUntil : Nat → Nat → Nat → Nat × Nat
  | 0, fn, sn => (fn, sn)
  | k + 1, fn, sn => if lsb fn || fn == 0 then (fn, sn) else shiftUntil k (fn / 2) (sn / 2)

/-- Shift while the low bit of `fn` is set (at most 64 steps). -/
def shiftWhileSet : Nat → Nat → Nat → Nat × Nat
  | 0, fn, sn => (fn, sn)
  | k + 1, fn, sn => if lsb fn then shiftWhileSet k (fn / 2) (sn / 2) else (fn, sn)

def inclusionLoop : List ByteArray → Nat → Nat → ByteArray → Option (ByteArray × Nat)
  | [], _, sn, r => some (r, sn)
  | p :: ps, fn, sn, r =>
    if sn == 0 then none
    else if lsb fn || fn == sn then
      let r := nodeHash p r
      let (fn', sn') := if !lsb fn then shiftUntil 64 fn sn else (fn, sn)
      inclusionLoop ps (fn' / 2) (sn' / 2) r
    else inclusionLoop ps (fn / 2) (sn / 2) (nodeHash r p)

/-- RFC 9162 §2.1.3.2: the leaf, given by its canonical bytes, is at `index` in the tree of `size` with `root`. -/
@[gaimua_req "GM-ART-069"]
def verifyInclusion (leaf : ByteArray) (index size : Nat) (path : List ByteArray) (root : ByteArray) : Bool :=
  index < size &&
  match inclusionLoop path index (size - 1) (leafHash leaf) with
  | some (r, sn) => sn == 0 && Ncb1.bytesEq r root
  | none => false

def isPow2 (n : Nat) : Bool := n != 0 && (n &&& (n - 1)) == 0

def consistencyLoop : List ByteArray → Nat → Nat → ByteArray → ByteArray → Option (ByteArray × ByteArray × Nat)
  | [], _, sn, fr, sr => some (fr, sr, sn)
  | c :: cs, fn, sn, fr, sr =>
    if sn == 0 then none
    else if lsb fn || fn == sn then
      let fr := nodeHash c fr
      let sr := nodeHash c sr
      let (fn', sn') := if !lsb fn then shiftUntil 64 fn sn else (fn, sn)
      consistencyLoop cs (fn' / 2) (sn' / 2) fr sr
    else consistencyLoop cs (fn / 2) (sn / 2) fr (nodeHash sr c)

/-- RFC 9162 §2.1.4.2: the tree of size `first` with root `firstRoot` is a prefix of the tree of size `second` with
root `secondRoot`. -/
@[gaimua_req "GM-ART-069"]
def verifyConsistency (first second : Nat) (firstRoot secondRoot : ByteArray) (proof : List ByteArray) : Bool :=
  if first == 0 || first > second then false
  else if first == second then proof.isEmpty && Ncb1.bytesEq firstRoot secondRoot
  else
    let proof := if isPow2 first then firstRoot :: proof else proof
    match proof with
    | [] => false
    | p0 :: rest =>
      let (fn, sn) := shiftWhileSet 64 (first - 1) (second - 1)
      match consistencyLoop rest fn sn p0 p0 with
      | some (fr, sr, sn') => sn' == 0 && Ncb1.bytesEq fr firstRoot && Ncb1.bytesEq sr secondRoot
      | none => false

/-- A Merkle path proves inclusion only; it is never the validation of what it commits (`[GM-ART-069]`). -/
@[gaimua_req "GM-ART-069"]
def readMerkle (asValidation : Bool) : J Unit :=
  if asValidation then
    refuse "F-REG-MERKLE-AS-VALIDATION" "reading" "an inclusion proof is not a validation of the committed content"
  else .ok ()

end GaiMua.Graph
