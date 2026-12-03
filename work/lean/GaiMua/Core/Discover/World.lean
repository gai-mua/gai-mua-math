module

public import GaiMua.Core.Formal.TrustedBase
public import GaiMua.Req

/-!
# Lean-carried worlds and their admission (M4-1; M4-PLAN §1.2, extension TGD)

A world of GMUS is carried by Lean: a list of declarations (definitions, theorems, structures, inductive types,
instances, abbreviations, or references to constants the library already has), a finite shadow the tower computes
on, and the obligations the world is asked to settle. Extending a world is adding declarations.

The kernel service elaborates the declarations in a process that has loaded Mathlib, replays every added constant
through the kernel, computes each one's axiom closure, checks the non-emptiness witnesses and re-runs the
obligations. What it found is an **admission report**; this module decides the report, and `admit_sound` states
exactly what an admitted world satisfies (the decision is `admissible`; `decideAdmission` returns it with the failure
code of the first condition that fails):

1. **replayed**: every declaration was elaborated and its constants replayed through the kernel;
2. **within the trusted base**: the axiom closure of every declaration is inside the three admitted axioms, and no
   declaration carries an implementation override, `unsafe` or `partial` (so a world adds no axiom: it is a
   definitional extension of Lean with `propext`, `Classical.choice` and `Quot.sound`, and everything proved in it
   is a theorem of that theory);
3. **non-empty**: at least one witness, and every witness is a term of its carrier checked by the kernel — the
   evidence that the world's structures are inhabited and its hypotheses jointly satisfiable;
4. **the declared predecessor**: an extension names the digest of the world it extends, and the report's
   predecessor is that one;
5. **the reopened obligations**: every obligation the extension was made to reopen is now proved.

The report is evidence produced by ring R2 around the kernel's replay (ring R0); the decision and its theorem are here
in ring R1. What a world means mathematically is not decided here: that is the fidelity of its statements (Chapter
68) and the alignment of its shadow (`AlignSpan`, `AlignQuadratic`).
-/

@[expose] public section

namespace GaiMua.Discover

/-- The kinds of declaration a world may carry. `axiom`, `opaque` and `example` are not among them. -/
inductive DeclKind where
  | definition | theorem | structure | inductive | instance | abbrev | reference
  deriving DecidableEq, Repr

def DeclKind.ofString : String → Option DeclKind
  | "definition" => some .definition
  | "theorem" => some .theorem
  | "structure" => some .structure
  | "inductive" => some .inductive
  | "instance" => some .instance
  | "abbrev" => some .abbrev
  | "reference" => some .reference
  | _ => none

/-- What the kernel service found for one declaration. -/
structure DeclEvidence where
  name : String
  kind : DeclKind
  replayed : Bool
  axioms : List String
  override : Bool
  deriving DecidableEq, Repr

/-- A non-emptiness witness: a term of a carrier, and whether the kernel accepted it. -/
structure WitnessEvidence where
  carrier : String
  checked : Bool
  deriving DecidableEq, Repr

/-- An obligation of the world and its status after the re-run: `proved`, `open` or `refuted`. -/
structure ObligationEvidence where
  name : String
  status : String
  deriving DecidableEq, Repr

structure AdmissionReport where
  world : String
  predecessor : Option String
  expectedPredecessor : Option String
  decls : List DeclEvidence
  witnesses : List WitnessEvidence
  obligations : List ObligationEvidence
  reopens : List String
  deriving DecidableEq, Repr

def withinBase (axs : List String) : Bool := axs.all (TrustedBase.admittedAxioms.contains ·)

def proved (os : List ObligationEvidence) (q : String) : Bool :=
  os.any fun o => o.name == q && o.status == "proved"

/-- One declaration is admissible: replayed, within the trusted base, no override. -/
def declOk (d : DeclEvidence) : Bool := d.replayed && withinBase d.axioms && !d.override

/-- The decision on an admission report. -/
def admissible (r : AdmissionReport) : Bool :=
  !r.decls.isEmpty && r.decls.all declOk && !r.witnesses.isEmpty && r.witnesses.all (·.checked) &&
    r.predecessor == r.expectedPredecessor && r.reopens.all (proved r.obligations)

/-- The failure code of the first condition that fails (for the record; the decision is `admissible`). -/
def failure (r : AdmissionReport) : String × String :=
  if r.decls.isEmpty then ("F-TGD-WORLD-EMPTY-DECLARATIONS", "a world carries at least one declaration")
  else if !r.decls.all (·.replayed) then
    ("F-TGD-WORLD-NOT-REPLAYED", "a declaration was not elaborated and replayed through the kernel")
  else if !r.decls.all (withinBase ·.axioms) then
    ("F-TGD-WORLD-AXIOM", "a declaration rests on an axiom outside the trusted base")
  else if r.decls.any (·.override) then
    ("F-TGD-WORLD-OVERRIDE", "a declaration carries an implementation override, unsafe or partial")
  else if r.witnesses.isEmpty || !r.witnesses.all (·.checked) then
    ("F-TGD-WORLD-EMPTY", "a world is admitted only with kernel-checked witnesses of its carriers")
  else if r.predecessor != r.expectedPredecessor then
    ("F-TGD-WORLD-PREDECESSOR", "the report's predecessor is not the world the extension names")
  else ("F-TGD-WORLD-NOT-REOPENED", "an obligation the extension was to reopen is not proved")

def decideAdmission (r : AdmissionReport) : Except (String × String) Unit :=
  if admissible r then .ok () else .error (failure r)

/-- **What an admitted world satisfies** (M4-PLAN §1.2, the four conditions and the predecessor). -/
@[gaimua_req "GM-TGD-001"]
theorem admit_sound (r : AdmissionReport) (h : admissible r = true) :
    r.decls ≠ [] ∧
    (∀ d ∈ r.decls, d.replayed = true ∧ (∀ a ∈ d.axioms, a ∈ TrustedBase.admittedAxioms) ∧ d.override = false) ∧
    r.witnesses ≠ [] ∧ (∀ w ∈ r.witnesses, w.checked = true) ∧
    r.predecessor = r.expectedPredecessor ∧
    (∀ q ∈ r.reopens, ∃ o ∈ r.obligations, o.name = q ∧ o.status = "proved") := by
  simp only [admissible, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hd, hok⟩, hw⟩, hwc⟩, hp⟩, hq⟩ := h
  refine ⟨hd, fun d hd' => ?_, hw, hwc, hp, fun q hq' => ?_⟩
  · have := hok d hd'
    simp only [declOk, Bool.and_eq_true, Bool.not_eq_true', withinBase, List.all_eq_true,
      List.contains_iff_mem] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · have := hq q hq'
    simp only [proved, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    exact this

/-- The decision through `decideAdmission` is the same decision. -/
theorem admit_ok_iff (r : AdmissionReport) : decideAdmission r = .ok () ↔ admissible r = true := by
  unfold decideAdmission; split <;> simp_all

/-! ## Controls -/

def goodDecl : DeclEvidence := ⟨"W.carrier", .structure, true, ["propext"], false⟩
def goodReport : AdmissionReport :=
  ⟨"w", none, none, [goodDecl], [⟨"W.carrier", true⟩], [⟨"q", "proved"⟩], ["q"]⟩

/-- A complete report is admitted. -/
@[gaimua_req "GM-TGD-001"]
theorem admit_positive : admissible goodReport = true := by decide +kernel

/-- An axiom outside the trusted base is refused. -/
@[gaimua_req "GM-TGD-001"]
theorem admit_refuses_axiom :
    admissible { goodReport with decls := [{ goodDecl with axioms := ["sorryAx"] }] } = false := by decide +kernel

/-- A world without witnesses is refused. -/
@[gaimua_req "GM-TGD-001"]
theorem admit_refuses_empty : admissible { goodReport with witnesses := [] } = false := by decide +kernel

/-- An extension that does not reopen its obligation is refused. -/
@[gaimua_req "GM-TGD-001"]
theorem admit_refuses_unreopened :
    admissible { goodReport with obligations := [⟨"q", "open"⟩] } = false := by decide +kernel

/-- An extension of another world than the one it names is refused. -/
@[gaimua_req "GM-TGD-001"]
theorem admit_refuses_predecessor :
    admissible { goodReport with predecessor := some "other" } = false := by decide +kernel

/-- A declaration with an implementation override is refused. -/
@[gaimua_req "GM-TGD-001"]
theorem admit_refuses_override :
    admissible { goodReport with decls := [{ goodDecl with override := true }] } = false := by decide +kernel

end GaiMua.Discover
