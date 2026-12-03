module

public import GaiMua.Core.Artifact.World

/-!
# Chapter 38: GMUS and its boundary

The universe system proposes; it never certifies. The judgments below are the ones every component of Part V passes,
and the theorems state what an accepted judgment guarantees.

* **Ceilings** (`[GM-TRE-001]`). Each component has a registered ceiling (§38.1): `E` for MUE, GCL and the
  realisation prisms, `R` for MUF-H, `R` or `O` for TNCA, `S` for GRA, and no status at all for TRE and TNRA. An
  output is admitted only within the registered ceiling of its component (`admitOutput_sound`), the profile a
  component submits cannot widen it, and no composition with other premises lifts an admitted output above it
  (`compose_within`).
* **No authority from orchestration** (`[GM-TRE-002]`, `[GM-TRE-007]`, `[GM-MUE-031]`). A contract requiring evidence
  is satisfied only by receipts of authorities outside GMUS (`satisfy_sound`); agreement, routing and workflow
  structure, scores, analogies, component names and diagram shapes are each refused with their own code, and a
  component of GMUS never records an admission (`admitBy_sound`). A ranking orders the admissible options only
  (`best_admissible`).
* **The boundary** (`[GM-TRE-003]`). Traffic to and from the language system is a typed artifact of the direction's
  kinds under a declared contract (`cross_sound`); a deficit passed to a probe method and an internal call are refused.
* **Negatives** (`[GM-TRE-004]`). The five negatives are five constructors with five wire values (`Negative.tag_injective`),
  and an interface reporting them is admitted only when it reports all five as distinct values (`interfaceOk_sound`).
* **Axes and successors** (`[GM-TRE-005]`, `[GM-TRE-006]`). Every required axis carries an explicit disposition and a
  witness; an absent or inherited axis is refused, and the successor's axes are the stated ones whatever the
  predecessor (`successor_axes`, `successor_ignores_predecessor`). A successor has a new identity naming its
  predecessor (`successor_identity`); a change under the same identity is refused (`checkUpdate_sound`). The
  worked example of §38.11 is decided by the kernel (`example_attempt1` to `example_attempt4`).
* **The kernel interface** (`[GM-TRE-048]`, `[GM-TRE-049]`). Each reasoning operation inside a world is a call to the
  layers of Part IV that compute it (`route_sound`); a kernel result is bound to the world presented, the kernel's
  conformance hash and a licence grade of Chapter 37, and a verdict to the part of the site on which it holds
  (`bindResult_sound`).
* **The discovery interface** (`[GM-TRE-050]`). A campaign enters the cycle with its ledger and located failures; a
  candidate returns only through the admission path of Chapter 22 (`reenter_sound`).
-/

@[expose] public section

namespace GaiMua.Universe

open Check Identity

/-- Refuse with `code` unless `b`. -/
def req (b : Bool) (code field detail : String) : J Unit := if b then .ok () else refuse code field detail

theorem req_ok {b : Bool} {c f d : String} (h : req b c f d = .ok ()) : b = true := by
  unfold req at h; cases b <;> simp_all [refuse]

theorem req_bind_ok {α : Type} {b : Bool} {c f d : String} {k : Unit → J α} {v : α}
    (h : (req b c f d >>= k) = .ok v) : b = true ∧ k () = .ok v := by
  unfold req at h; cases b <;> simp_all [refuse, bind, Except.bind]

theorem forM_ok {α : Type} (l : List α) (f : α → J Unit) (h : l.forM f = .ok ()) : ∀ x ∈ l, f x = .ok () := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forM] at h
    cases hf : f a with
    | error e => rw [hf] at h; cases h
    | ok u =>
      rw [hf] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · cases u; exact hf
      · exact ih h x hx

/-- No element occurs twice. -/
def distinct {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

theorem distinct_nodup {α : Type} [BEq α] [LawfulBEq α] : ∀ l : List α, distinct l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact List.nodup_cons.mpr ⟨by simpa using h.1, distinct_nodup xs h.2⟩

theorem inj_of_nodup_map {α β : Type} (f : α → β) :
    ∀ l : List α, (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, x, hx, _, _, _ => by simp at hx
  | a :: l, h, x, hx, y, hy, he => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with hxa | hxl <;> rcases List.mem_cons.mp hy with hya | hyl
    · rw [hxa, hya]
    · subst hxa; exact absurd (by rw [he]; exact List.mem_map_of_mem hyl) h.1
    · subst hya; exact absurd (by rw [← he]; exact List.mem_map_of_mem hxl) h.1
    · exact inj_of_nodup_map f l h.2 x hxl y hyl he

/-! ## §38.1 Components and their ceilings -/

inductive Component where
  | mue | gcl | mufH | prisms | tre | tnca | tnra | gra
  deriving DecidableEq, Repr

namespace Component

def all : List Component := [mue, gcl, mufH, prisms, tre, tnca, tnra, gra]

theorem mem_all (c : Component) : c ∈ all := by cases c <;> decide

def tag : Component → String
  | mue => "MUE" | gcl => "GCL" | mufH => "MUF-H" | prisms => "PRISMS" | tre => "TRE" | tnca => "TNCA"
  | tnra => "TNRA" | gra => "GRA"

def ofTag? (s : String) : Option Component := all.find? (·.tag == s)

theorem ofTag_tag (c : Component) : ofTag? c.tag = some c := by cases c <;> decide

/-- The highest statuses an output of the component may carry (§38.1). TRE has none of its own and TNRA produces
operational dispositions only, so neither may emit a status. -/
def ceiling : Component → List Status
  | mue | gcl | prisms => [.E]
  | mufH => [.R]
  | tnca => [.R, .O]
  | gra => [.S]
  | tre | tnra => []

end Component

/-- `s` is within a ceiling when it is admissible from one of the ceiling's codes. -/
def within (ceil : List Status) (s : Status) : Bool := ceil.any fun c => decide (s ≤ c)

/-- Every component has a registered ceiling, and a status no code of it admits is above it (T-GMU-001). -/
@[gaimua_req "GM-TRE-001"]
theorem gra_never_E : within Component.gra.ceiling .E = false := by decide

/-- No conclusion composed from premises that include an admitted output is above that output's ceiling. -/
@[gaimua_req "GM-TRE-001"]
theorem compose_within (ceil : List Status) (ps : List Status) (p : Status) (hp : p ∈ ps) (h : within ceil p = true) :
    within ceil (Status.compose ps) = true := by
  unfold within at *
  obtain ⟨c, hc, hle⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨c, hc, decide_eq_true
    (Status.le_trans' _ _ _ (Status.compose_le ps p hp) (of_decide_eq_true hle))⟩

inductive Plane where
  | A | B | C | D | E
  deriving DecidableEq, Repr

/-- `UniverseComponentProfile` (§38.8). -/
structure Profile where
  component : Component
  plane : Plane
  ceiling : List Status
  permitted : List String
  forbidden : List String
  boundary : List String
  deriving Repr

/-- The kinds no component of GMUS may emit: checking, receipt, status and publication belong to independent
authorities (§38.2). -/
def certifyingKinds : List String := ["certificate", "receipt", "admission", "status-assignment", "publication"]

/-- A profile is admitted when it names a nonempty set of permitted kinds, none certifying, and claims no status
beyond the registered ceiling of its component. -/
@[gaimua_req "GM-TRE-001"]
def checkProfile (p : Profile) : J Unit := do
  req (!p.permitted.isEmpty) "F-GMU-CEILING-EXCEEDED" "permitted_output_kinds" "a component emits a nonempty set of kinds"
  req (p.permitted.all (!certifyingKinds.contains ·)) "F-GMU-CEILING-EXCEEDED" "permitted_output_kinds"
    "no component of GMUS certifies; checking, receipt, status and publication belong to independent authorities"
  req (p.ceiling.all (within p.component.ceiling)) "F-GMU-CEILING-EXCEEDED" "epistemic_ceiling"
    s!"the registered ceiling of {p.component.tag} is {p.component.ceiling.map Status.toWire}"

/-- An output of a component: its kind and, if it carries one, its status. The ceiling applied is the registered one,
never the profile's. -/
@[gaimua_req "GM-TRE-001"]
def admitOutput (p : Profile) (kind : String) (status : Option Status) : J Unit := do
  req (p.permitted.contains kind && !certifyingKinds.contains kind && !p.forbidden.contains kind)
    "F-GMU-CEILING-EXCEEDED" "artifact_kind" s!"{p.component.tag} may not emit {kind}"
  match status with
  | none => .ok ()
  | some s =>
    req (within p.component.ceiling s) "F-GMU-CEILING-EXCEEDED" "status"
      s!"{s.toWire} is above the ceiling of {p.component.tag}"

/-- An admitted output is of a permitted, non-certifying kind, and its status is within the registered ceiling of its
component. -/
@[gaimua_req "GM-TRE-001"]
theorem admitOutput_sound (p : Profile) (kind : String) (status : Option Status)
    (h : admitOutput p kind status = .ok ()) :
    p.permitted.contains kind = true ∧ certifyingKinds.contains kind = false ∧
      ∀ s, status = some s → within p.component.ceiling s = true := by
  unfold admitOutput at h
  obtain ⟨h1, h2⟩ := req_bind_ok h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h1
  refine ⟨h1.1.1, h1.1.2, fun s hs => ?_⟩
  subst hs
  exact req_ok h2

/-- Every output above the registered ceiling is refused, whatever the profile says (T-GMU-001). -/
@[gaimua_req "GM-TRE-001"]
theorem above_refused (p : Profile) (kind : String) (s : Status) (h : within p.component.ceiling s = false) :
    admitOutput p kind (some s) ≠ .ok () := fun hok => by
  have := ((admitOutput_sound p kind (some s) hok).2.2 s rfl)
  simp_all

/-! ## §38.2, §38.6, §38.7 Evidence, scores and analogy -/

/-- What is offered in support of a contract requiring evidence. -/
inductive Support where
  | receipt (authority ref : String)
  | agreement (components : List String)
  | routing | workflow
  | score (kind : String)
  | analogy | componentName | diagramShape
  deriving DecidableEq, Repr

/-- An authority is independent of GMUS when it is named and is not a component of GMUS. -/
def independent (a : String) : Bool := !a.isEmpty && (Component.ofTag? a).isNone

def Support.judge : Support → J Unit
  | .receipt a r => req (independent a && !r.isEmpty) "F-GMU-ORCHESTRATION-AUTHORITY" "receipt"
      "a receipt is issued by an authority outside GMUS and names its reference"
  | .agreement _ => refuse "F-GMU-ORCHESTRATION-AUTHORITY" "support" "agreement between components is not evidence"
  | .routing => refuse "F-GMU-ORCHESTRATION-AUTHORITY" "support" "routing is not evidence"
  | .workflow => refuse "F-GMU-ORCHESTRATION-AUTHORITY" "support" "the structure of a workflow is not evidence"
  | .score k => refuse "F-GMU-SCORE-AS-EVIDENCE" "support" s!"a {k} score cannot satisfy a contract"
  | .analogy => refuse "F-GMU-ANALOGY-AS-EVIDENCE" "support" "an architectural analogy implies nothing"
  | .componentName => refuse "F-GMU-ANALOGY-AS-EVIDENCE" "support" "a component name implies nothing"
  | .diagramShape => refuse "F-GMU-ANALOGY-AS-EVIDENCE" "support" "a diagram shape implies nothing"

def judgeAll : List Support → J Unit
  | [] => .ok ()
  | s :: ss => do s.judge; judgeAll ss

/-- A contract requiring evidence is satisfied by a nonempty list of supports, every one of them judged. -/
@[gaimua_req "GM-TRE-002" "GM-TRE-007" "GM-MUE-031"]
def satisfy (supports : List Support) : J Unit := do
  req (!supports.isEmpty) "F-GMU-ORCHESTRATION-AUTHORITY" "support" "a contract requiring evidence names its receipts"
  judgeAll supports

theorem Support.judge_ok (s : Support) (h : s.judge = .ok ()) :
    ∃ a r, s = .receipt a r ∧ independent a = true ∧ r.isEmpty = false := by
  cases s with
  | receipt a r =>
    have := req_ok h
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
    exact ⟨a, r, rfl, this.1, this.2⟩
  | _ => simp_all [Support.judge, refuse]

theorem judgeAll_ok (ss : List Support) (h : judgeAll ss = .ok ()) : ∀ s ∈ ss, s.judge = .ok () := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    unfold judgeAll at h
    cases hs : s.judge with
    | error e => simp_all [bind, Except.bind]
    | ok u =>
      rw [hs] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hs
      · exact ih h x hx

/-- A satisfied contract rests on receipts alone, each issued by an authority outside GMUS: no agreement, routing,
workflow, score, analogy, name or diagram shape is among its supports. -/
@[gaimua_req "GM-TRE-002" "GM-TRE-007" "GM-MUE-031"]
theorem satisfy_sound (ss : List Support) (h : satisfy ss = .ok ()) :
    ss ≠ [] ∧ ∀ s ∈ ss, ∃ a r, s = .receipt a r ∧ independent a = true := by
  unfold satisfy at h
  obtain ⟨h1, h2⟩ := req_bind_ok h
  refine ⟨by simpa using h1, fun s hs => ?_⟩
  obtain ⟨a, r, e, ha, _⟩ := Support.judge_ok s (judgeAll_ok ss h2 s hs)
  exact ⟨a, r, e, ha⟩

/-- An admission is recorded by an authority outside GMUS; the proposer does not adjudicate (§38.11, attempt 4). -/
@[gaimua_req "GM-TRE-002"]
def admitBy (admitter : String) : J Unit :=
  req (independent admitter) "F-GMU-PROPOSER-ADJUDICATES" "admitted_by"
    "a component of GMUS proposes; admission belongs to an independent authority"

@[gaimua_req "GM-TRE-002"]
theorem admitBy_sound (c : Component) : admitBy c.tag ≠ .ok () := fun h => by
  have := req_ok h
  simp [independent, Component.ofTag_tag] at this

/-- The best admissible option under a ranking: the ranking orders the admissible options and nothing else. -/
def best (admissible : List String) (ranking : List (String × Int)) : Option String :=
  (ranking.filter (fun x => admissible.contains x.1)).foldl
    (fun acc x => match acc with
      | none => some x
      | some y => if y.2 < x.2 then some x else some y) none |>.map (·.1)

theorem foldl_best_mem (l : List (String × Int)) (acc : Option (String × Int)) (x : String × Int)
    (h : l.foldl (fun acc x => match acc with
      | none => some x
      | some y => if y.2 < x.2 then some x else some y) acc = some x) :
    x ∈ l ∨ acc = some x := by
  induction l generalizing acc with
  | nil => exact .inr h
  | cons y l ih =>
    rcases ih _ h with h' | h'
    · exact .inl (List.mem_cons_of_mem _ h')
    · cases acc with
      | none => simp at h'; exact .inl (h' ▸ List.mem_cons_self)
      | some z =>
        simp only at h'
        split at h'
        · simp at h'; exact .inl (h' ▸ List.mem_cons_self)
        · exact .inr h'

/-- Whatever the ranking, the option it selects is admissible (`[GM-TRE-007]`). -/
@[gaimua_req "GM-TRE-007"]
theorem best_admissible (adm : List String) (rk : List (String × Int)) (x : String) (h : best adm rk = some x) :
    adm.contains x = true := by
  unfold best at h
  obtain ⟨⟨y, n⟩, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  rcases foldl_best_mem _ none _ hy with hm | hm
  · exact (List.mem_filter.mp hm).2
  · simp at hm

/-- A selection is refused when its option is inadmissible, whatever its rank. -/
@[gaimua_req "GM-TRE-007"]
def select (admissible : List String) (chosen : String) : J Unit :=
  req (admissible.contains chosen) "F-GMU-RANKING-OVERRIDE" "selection"
    s!"{chosen} is inadmissible; a ranking does not override the judgment"

/-! ## §38.3 The GMUS–GMLS boundary -/

inductive Side where
  | universe | language
  deriving DecidableEq, Repr

/-- The kinds that may cross from a side: obstructions and expressivity pressures from the universe system; proposed
notation, grammar and semantic groundings from the language system. -/
def Side.kinds : Side → List String
  | .universe => ["obstruction", "expressivity-pressure"]
  | .language => ["notation-proposal", "grammar-proposal", "semantic-grounding"]

inductive Crossing where
  | artifact (kind contract : String)
  | deficitToProbe (method : String)
  | internalCall (procedure : String)
  deriving DecidableEq, Repr

@[gaimua_req "GM-TRE-003"]
def cross (from_ : Side) (contracts : List String) : Crossing → J Unit
  | .artifact k c => do
    req (from_.kinds.contains k) "F-GMU-BOUNDARY-BYPASS" "artifact_kind" s!"{k} is not a typed artifact of the boundary"
    req (contracts.contains c) "F-GMU-BOUNDARY-BYPASS" "contract" s!"{c} is not a declared boundary contract"
  | .deficitToProbe m => refuse "F-GMU-BOUNDARY-BYPASS" "crossing" s!"a deficit is not passed directly to {m}"
  | .internalCall p => refuse "F-GMU-BOUNDARY-BYPASS" "crossing" s!"{p} is an internal procedure of the other side"

/-- What crosses the boundary is a typed artifact of the sending side's kinds, under a declared contract. -/
@[gaimua_req "GM-TRE-003"]
theorem cross_sound (s : Side) (cs : List String) (x : Crossing) (h : cross s cs x = .ok ()) :
    ∃ k c, x = .artifact k c ∧ s.kinds.contains k = true ∧ cs.contains c = true := by
  cases x with
  | artifact k c =>
    obtain ⟨h1, h2⟩ := req_bind_ok h
    exact ⟨k, c, rfl, h1, req_ok h2⟩
  | _ => simp_all [cross, refuse]

/-! ## §38.4 Distinct negatives -/

inductive Negative where
  | unknown | unsupported | forgotten | lost | forbidden
  deriving DecidableEq, Repr

def Negative.all : List Negative := [.unknown, .unsupported, .forgotten, .lost, .forbidden]

def Negative.tag : Negative → String
  | .unknown => "Unknown" | .unsupported => "Unsupported" | .forgotten => "Forgotten" | .lost => "Lost"
  | .forbidden => "Forbidden"

@[gaimua_req "GM-TRE-004"]
theorem Negative.tag_injective (a b : Negative) (h : a.tag = b.tag) : a = b := by
  cases a <;> cases b <;> simp_all [Negative.tag]

/-- An interface reports each of the five negatives, as five distinct values. -/
@[gaimua_req "GM-TRE-004"]
def interfaceOk (report : List (Negative × String)) : J Unit := do
  req (Negative.all.all fun n => report.any (·.1 == n)) "F-GMU-NEGATIVE-COLLAPSED" "report"
    "each of unknown, unsupported, forgotten, lost and forbidden is reported"
  req (distinct (report.map (·.2)) && distinct (report.map (·.1)))
    "F-GMU-NEGATIVE-COLLAPSED" "report" "two negatives are reported as one value"

/-- An admitted interface maps distinct negatives to distinct values. -/
@[gaimua_req "GM-TRE-004"]
theorem interfaceOk_sound (rep : List (Negative × String)) (h : interfaceOk rep = .ok ()) :
    ∀ x ∈ rep, ∀ y ∈ rep, x.2 = y.2 → x.1 = y.1 := by
  unfold interfaceOk at h
  obtain ⟨_, h2⟩ := req_bind_ok h
  have h2 := req_ok h2
  simp only [Bool.and_eq_true] at h2
  intro x hx y hy hxy
  rw [inj_of_nodup_map _ rep (distinct_nodup _ h2.1) x hx y hy hxy]

/-! ## §38.5 Axes, dispositions and successor identity -/

/-- The disposition of an axis (`DispositionAxis`, §38.8); absence is not one of them. -/
inductive Disposition where
  | set (value : String)
  | explicitNone
  | negative (n : Negative)
  deriving DecidableEq, Repr

structure Axis where
  id : String
  disposition : Disposition
  witness : String
  deriving DecidableEq, Repr

/-- An axis as submitted: stated, left empty, or taken from a predecessor. -/
inductive RawAxis where
  | stated (a : Axis)
  | absent (id : String)
  | inherited (id predecessor : String)
  deriving DecidableEq, Repr

def RawAxis.id : RawAxis → String
  | .stated a => a.id
  | .absent i => i
  | .inherited i _ => i

def checkAxis : RawAxis → J Axis
  | .stated a => do
    req (!a.witness.isEmpty) "F-GMU-AXIS-ABSENT" a.id "an axis names its witness or open obligation"
    .ok a
  | .absent i => refuse "F-GMU-AXIS-ABSENT" i "the axis carries no explicit disposition; absence is not inheritance"
  | .inherited i p => refuse "F-GMU-INHERITED-SILENTLY" i s!"the value is taken from {p}; restate it"

/-- The axes of a record: every required axis is stated, each once, with a witness. -/
@[gaimua_req "GM-TRE-005"]
def checkAxes (required : List String) (raw : List RawAxis) : J (List Axis) := do
  let axes ← raw.mapM checkAxis
  req (required.all fun r => axes.any (·.id == r)) "F-GMU-AXIS-ABSENT" "axes"
    s!"every axis carries an explicit disposition: {required.filter fun r => !axes.any (·.id == r)}"
  req (distinct (axes.map (·.id))) "F-GMU-AXIS-ABSENT" "axes" "an axis is stated once"
  .ok axes

theorem checkAxis_ok (r : RawAxis) (a : Axis) (h : checkAxis r = .ok a) : r = .stated a ∧ a.witness.isEmpty = false := by
  cases r with
  | stated b =>
    obtain ⟨h1, h2⟩ := req_bind_ok h
    cases h2
    exact ⟨rfl, by simpa using h1⟩
  | _ => simp_all [checkAxis, refuse]

theorem mapM_checkAxis (rs : List RawAxis) (as : List Axis) (h : rs.mapM checkAxis = .ok as) :
    rs = as.map .stated ∧ ∀ a ∈ as, a.witness.isEmpty = false := by
  induction rs generalizing as with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp
  | cons r rs ih =>
    rw [List.mapM_cons] at h
    cases hr : checkAxis r with
    | error e => rw [hr] at h; cases h
    | ok a =>
      rw [hr] at h
      cases hrs : rs.mapM checkAxis with
      | error e => rw [hrs] at h; cases h
      | ok as' =>
        rw [hrs] at h
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        have h1 := checkAxis_ok r a hr
        obtain ⟨e, w⟩ := ih as' hrs
        refine ⟨by rw [h1.1, e]; rfl, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h1.2
        · exact w x hx

/-- Every required axis of an accepted record is stated, with a witness, and the record's axes are exactly the
stated ones: nothing is absent and nothing is inherited. -/
@[gaimua_req "GM-TRE-005"]
theorem checkAxes_sound (req' : List String) (raw : List RawAxis) (as : List Axis) (h : checkAxes req' raw = .ok as) :
    raw = as.map .stated ∧ (∀ a ∈ as, a.witness.isEmpty = false) ∧ ∀ r ∈ req', ∃ a ∈ as, a.id = r := by
  unfold checkAxes at h
  cases hm : raw.mapM checkAxis with
  | error e => simp_all [bind, Except.bind]
  | ok as' =>
    rw [hm] at h
    simp only [bind, Except.bind] at h
    obtain ⟨h1, h2⟩ := req_bind_ok h
    obtain ⟨_, h3⟩ := req_bind_ok h2
    cases h3
    obtain ⟨e, w⟩ := mapM_checkAxis raw _ hm
    refine ⟨e, w, fun r hr => ?_⟩
    obtain ⟨a, ha, hid⟩ := List.any_eq_true.mp (List.all_eq_true.mp h1 r hr)
    exact ⟨a, ha, by simpa using hid⟩

/-- A candidate: its lineage and version are its identity; its axes are its semantic entries. -/
structure Candidate where
  lineage : String
  version : Nat
  predecessor : Option Nat
  axes : List Axis
  deriving DecidableEq, Repr

def Candidate.ident (c : Candidate) : String × Nat := (c.lineage, c.version)

/-- The successor of a candidate: a new version naming its predecessor, with the axes as stated. -/
@[gaimua_req "GM-TRE-005" "GM-TRE-006"]
def successor (pred : Candidate) (required : List String) (raw : List RawAxis) : J Candidate := do
  let axes ← checkAxes required raw
  .ok ⟨pred.lineage, pred.version + 1, some pred.version, axes⟩

/-- The successor's axes are the stated ones, never values taken from the predecessor. -/
@[gaimua_req "GM-TRE-005"]
theorem successor_ignores_predecessor (p p' : Candidate) (rq : List String) (raw : List RawAxis) (c : Candidate)
    (h : successor p rq raw = .ok c) : ∃ c', successor p' rq raw = .ok c' ∧ c'.axes = c.axes := by
  unfold successor at *
  cases hc : checkAxes rq raw with
  | error e => simp_all [bind, Except.bind]
  | ok as => simp_all [bind, Except.bind]; subst h; rfl

/-- A successor has a new identity in the same lineage, and names its predecessor. -/
@[gaimua_req "GM-TRE-006"]
theorem successor_identity (p : Candidate) (rq : List String) (raw : List RawAxis) (c : Candidate)
    (h : successor p rq raw = .ok c) : c.ident ≠ p.ident ∧ c.lineage = p.lineage ∧ c.predecessor = some p.version := by
  unfold successor at h
  cases hc : checkAxes rq raw with
  | error e => simp_all [bind, Except.bind]
  | ok as =>
    simp_all [bind, Except.bind]
    subst h
    simp [Candidate.ident]

/-- An update of a recorded candidate is refused when it changes a semantic entry and keeps the identity, or when a new
version does not name the version it supersedes. -/
@[gaimua_req "GM-TRE-006"]
def checkUpdate (old new : Candidate) : J Unit := do
  req (!(new.ident == old.ident && new.axes != old.axes)) "F-GMU-EDIT-IN-PLACE" "axes"
    "a change to a semantic entry produces a successor candidate identity"
  req (!(new.lineage == old.lineage && new.version != old.version && new.predecessor != some old.version))
    "F-GMU-EDIT-IN-PLACE" "predecessor" "a successor names the version it supersedes"

/-- An accepted update under the same identity changes no semantic entry. -/
@[gaimua_req "GM-TRE-006"]
theorem checkUpdate_sound (o n : Candidate) (h : checkUpdate o n = .ok ()) (hi : n.ident = o.ident) : n.axes = o.axes := by
  unfold checkUpdate at h
  have h1 := (req_bind_ok h).1
  simp_all

/-! ## §38.11 The worked example -/

namespace Example

def axisIds : List String :=
  ["coefficient-system", "base", "topology", "locality", "category-height", "equality-strength", "invariants",
   "transport-policy", "identity-policy", "resource-boundary", "admission-checks", "obstruction-refs"]

def axisOf (i : String) (v : String) : Axis := ⟨i, .set v, s!"w:{i}"⟩

def original : Candidate := ⟨"world-7", 3, some 2, axisIds.map fun i => axisOf i "v0"⟩

def changed (i : String) : String := if i == "coefficient-system" then "v1" else "v0"

/-- Attempt 1: the coefficient axis is changed in place on the existing candidate. -/
def attempt1 : Candidate := { original with axes := axisIds.map fun i => axisOf i (changed i) }

/-- Attempt 2: a successor with the coefficient axis changed and the other eleven left empty. -/
def attempt2 : List RawAxis :=
  axisIds.map fun i => if i == "coefficient-system" then .stated (axisOf i "v1") else .absent i

/-- Attempt 3: a successor with all twelve axes explicit. -/
def attempt3 : List RawAxis := axisIds.map fun i => .stated (axisOf i (changed i))

theorem twelve : axisIds.length = 12 := rfl

/-- Attempt 1 is refused with `F-GMU-EDIT-IN-PLACE`. -/
@[gaimua_req "GM-TRE-006"]
theorem example_attempt1 : (checkUpdate original attempt1).toOption = none ∧
    (match checkUpdate original attempt1 with | .error r => r.code | .ok _ => "") = "F-GMU-EDIT-IN-PLACE" := by
  decide +kernel

/-- Attempt 2 is refused with `F-GMU-AXIS-ABSENT`: absence is not inheritance. -/
@[gaimua_req "GM-TRE-005"]
theorem example_attempt2 :
    (match successor original axisIds attempt2 with | .error r => r.code | .ok _ => "") = "F-GMU-AXIS-ABSENT" := by
  decide +kernel

/-- Attempt 3 is admitted as a new candidate, version 4 superseding version 3, and the update check passes. -/
@[gaimua_req "GM-TRE-005" "GM-TRE-006"]
theorem example_attempt3 :
    (match successor original axisIds attempt3 with
      | .ok c => c.version == 4 && c.predecessor == some 3 && c.axes.length == 12 &&
          (checkUpdate original c matches .ok ())
      | .error _ => false) = true := by
  decide +kernel

/-- Attempt 3 enters at ceiling `R` from TNCA; attempt 4, the proposer recording it as admitted, is refused. -/
@[gaimua_req "GM-TRE-001" "GM-TRE-002"]
theorem example_attempt4 : within Component.tnca.ceiling .R = true ∧ within Component.tnca.ceiling .E = false ∧
    admitBy Component.tnca.tag ≠ .ok () :=
  ⟨by decide, by decide, admitBy_sound .tnca⟩

end Example

/-! ## §38.10 The kernel interface -/

/-- The reasoning operations a component of Parts V and VI may need inside a world. -/
inductive Op where
  | localization | sheafEmbedding | gluing | descent | obstruction | internalLogic | changeOfBase
  deriving DecidableEq, Repr

def Op.all : List Op := [.localization, .sheafEmbedding, .gluing, .descent, .obstruction, .internalLogic, .changeOfBase]

def Op.tag : Op → String
  | .localization => "localization" | .sheafEmbedding => "sheaf-embedding" | .gluing => "gluing"
  | .descent => "descent" | .obstruction => "obstruction" | .internalLogic => "internal-logic"
  | .changeOfBase => "change-of-base"

def Op.ofTag? (s : String) : Option Op := Op.all.find? (·.tag == s)

/-- The layers of Part IV that compute each operation (§38.10): L0 the context site; L1–L2 sheaf embedding and descent
attention; L3–L4 nucleus activation and the descent solver; L5 the obstruction head; L6 the internal logic head; L7–L8
holonomy and change of base. -/
def Op.layers : Op → List String
  | .localization => ["L0"]
  | .sheafEmbedding => ["L1"]
  | .gluing => ["L3", "L4"]
  | .descent => ["L2", "L4"]
  | .obstruction => ["L5"]
  | .internalLogic => ["L6"]
  | .changeOfBase => ["L7", "L8"]

/-- How a component computes an operation: by calling a layer of the kernel, or by a routine of its own. -/
inductive Impl where
  | kernel (layer : String)
  | localRoutine (name : String)
  deriving DecidableEq, Repr

@[gaimua_req "GM-TRE-048"]
def route (op : Op) : Impl → J Unit
  | .kernel l => req (op.layers.contains l) "F-GMU-SECOND-KERNEL" "layer" s!"{op.tag} is computed by {op.layers}, not {l}"
  | .localRoutine n => refuse "F-GMU-SECOND-KERNEL" "implementation"
      s!"{n} computes {op.tag} outside the kernel of Part IV"

/-- A configuration: every reasoning call of a component is routed to the kernel. -/
@[gaimua_req "GM-TRE-048"]
def checkConfig : List (Op × Impl) → J Unit
  | [] => .ok ()
  | (o, i) :: cs => do route o i; checkConfig cs

/-- An accepted call is a call to a layer of Part IV that computes the operation. -/
@[gaimua_req "GM-TRE-048"]
theorem route_sound (o : Op) (i : Impl) (h : route o i = .ok ()) : ∃ l, i = .kernel l ∧ o.layers.contains l = true := by
  cases i with
  | kernel l => exact ⟨l, rfl, req_ok h⟩
  | localRoutine n => simp_all [route, refuse]

@[gaimua_req "GM-TRE-048"]
theorem checkConfig_sound (cs : List (Op × Impl)) (h : checkConfig cs = .ok ()) :
    ∀ c ∈ cs, ∃ l, c.2 = .kernel l ∧ c.1.layers.contains l = true := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨o, i⟩ := c
    unfold checkConfig at h
    cases hr : route o i with
    | error e => simp_all [bind, Except.bind]
    | ok u =>
      rw [hr] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact route_sound o i hr
      · exact ih h x hx

/-- The licence grades of Chapter 37. -/
def licenceGrades : List String := ["S0", "S1", "S2"]

/-- A result returned by the kernel, as received. -/
structure KernelResult where
  world : Option String
  version : Option String
  conformance : Option String
  licence : Option String
  verdict : Bool
  support : Option (List (List Nat))
  deriving DecidableEq, Repr

/-- The world presented to the kernel: a context site (its contexts) with its identity and version. -/
structure Presented where
  world : String
  version : String
  contexts : List (List Nat)
  deriving DecidableEq, Repr

@[gaimua_req "GM-TRE-049"]
def bindResult (w : Presented) (kernelHash : String) (r : KernelResult) : J Unit := do
  req (r.world == some w.world && r.version == some w.version) "F-GMU-KERNEL-RESULT-UNBOUND" "world"
    "a kernel result carries the identity and version of the world it was computed in"
  req (r.conformance == some kernelHash) "F-GMU-KERNEL-RESULT-UNBOUND" "conformance_hash"
    "a kernel result carries the kernel's conformance hash"
  req (r.licence.any licenceGrades.contains) "F-GMU-KERNEL-RESULT-UNBOUND" "licence" "a kernel result carries its licence grade"
  req (!r.verdict || r.support.any fun s => !s.isEmpty && s.all w.contexts.contains) "F-GMU-KERNEL-RESULT-UNBOUND" "support"
    "a verdict carries the part of the site on which it holds"

/-- A bound result names the world presented, the kernel's conformance hash and a licence grade of Chapter 37, and a
bound verdict names a nonempty part of the presented site on which it holds. -/
@[gaimua_req "GM-TRE-049"]
theorem bindResult_sound (w : Presented) (k : String) (r : KernelResult) (h : bindResult w k r = .ok ()) :
    r.world = some w.world ∧ r.version = some w.version ∧ r.conformance = some k ∧
      (∃ g, r.licence = some g ∧ g ∈ licenceGrades) ∧
      (r.verdict = true → ∃ s, r.support = some s ∧ s ≠ [] ∧ ∀ c ∈ s, c ∈ w.contexts) := by
  unfold bindResult at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  obtain ⟨h2, h⟩ := req_bind_ok h
  obtain ⟨h3, h⟩ := req_bind_ok h
  have h4 := req_ok h
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
  refine ⟨h1.1, h1.2, h2, ?_, fun hv => ?_⟩
  · cases hl : r.licence with
    | none => simp_all
    | some g => simp_all
  · simp only [hv, Bool.not_true, Bool.false_or] at h4
    cases hs : r.support with
    | none => simp_all
    | some s =>
      simp only [hs, Option.any_some, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        List.isEmpty_eq_false_iff, List.all_eq_true, List.contains_iff_mem] at h4
      exact ⟨s, rfl, h4.1, h4.2⟩

/-! ## §38.10 The discovery interface -/

/-- A campaign as it enters the discovery cycle: its ledger, and its failures with the place each occurred. -/
structure CampaignRecord where
  campaign : String
  ledger : List String
  failures : List (String × String)
  deriving DecidableEq, Repr

@[gaimua_req "GM-TRE-050"]
def enterCycle (c : CampaignRecord) : J Unit := do
  req (!c.campaign.isEmpty && !c.ledger.isEmpty) "F-GMU-DISCOVERY-BYPASS" "ledger"
    "a campaign enters the discovery cycle as a typed record with its ledger"
  req (c.failures.all fun f => !f.1.isEmpty && !f.2.isEmpty) "F-GMU-FAILURE-UNLOCATED" "failures"
    "a failure returns as a typed record located where it occurred"

/-- How a candidate returned by the discovery layer enters GMUS. -/
inductive Entry where
  | viaAdmission (candidate : Json) (passed : List String)
  | direct (candidate : Json)

/-- A returned candidate enters only through the admission path of Chapter 22: it is a candidate world citing its
obstructions, and every admission check it names has passed. -/
@[gaimua_req "GM-TRE-050"]
def reenter : Entry → J Unit
  | .viaAdmission c passed => do World.judgeCandidateWorld c; World.admitCandidate c passed
  | .direct _ => refuse "F-GMU-DISCOVERY-BYPASS" "entry" "a candidate from the discovery layer enters only by admission"

@[gaimua_req "GM-TRE-050"]
theorem reenter_sound (e : Entry) (h : reenter e = .ok ()) :
    ∃ c p, e = .viaAdmission c p ∧ World.judgeCandidateWorld c = .ok () ∧ World.admitCandidate c p = .ok () := by
  cases e with
  | viaAdmission c p =>
    simp only [reenter] at h
    cases h1 : World.judgeCandidateWorld c with
    | error x => rw [h1] at h; cases h
    | ok u =>
      cases u
      rw [h1] at h
      simp only [bind, Except.bind] at h
      exact ⟨c, p, rfl, h1, h⟩
  | direct c => simp_all [reenter, refuse]

@[gaimua_req "GM-TRE-050"]
theorem enterCycle_sound (c : CampaignRecord) (h : enterCycle c = .ok ()) :
    c.ledger ≠ [] ∧ ∀ f ∈ c.failures, f.1 ≠ "" ∧ f.2 ≠ "" := by
  unfold enterCycle at h
  obtain ⟨h1, h⟩ := req_bind_ok h
  have h2 := req_ok h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, String.isEmpty_eq_false_iff] at h1
  refine ⟨by simpa using h1.2, fun f hf => ?_⟩
  have := List.all_eq_true.mp h2 f hf
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
  exact ⟨by simpa using this.1, by simpa using this.2⟩

end GaiMua.Universe
