module

public import GaiMua.Core.Bytes.Json

/-!
# Record shapes and their checker (Parts I and III: every "MUST carry all N fields" clause)

A record shape is a list of fields, each with a rule on its value, and two failure codes: the code for an absent
field and the code for a present field of the wrong form. `check` returns the first failure in field order, or
success. The theorem `check_sound` is the content of every clause of the form "a record MUST carry all of its
required fields": a record the checker accepts has every field of its shape, each satisfying its rule.

An absent member and a member whose value is `null` are different (`[GM-ART-015]`): the rule `arrOrNull` admits
an explicit `null` ("none applies", `[GM-KER-029]`), and every other rule refuses it.
-/

@[expose] public section

namespace GaiMua.Check

/-- What a field's value must be. -/
inductive Rule where
  /-- any value other than `null` -/
  | nonnull
  /-- a non-empty string -/
  | str
  /-- a SHA-256 digest: 64 lowercase hexadecimal characters -/
  | digest
  /-- an array, possibly empty -/
  | arr
  /-- a non-empty array -/
  | nonemptyArr
  /-- an array, or an explicit `null` meaning that none applies -/
  | arrOrNull
  /-- one of the listed strings -/
  | oneOf (xs : List String)
  /-- a natural number -/
  | nat
  /-- a boolean -/
  | bool
  /-- an object -/
  | obj

def isHexLower (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f')

def isDigest (s : String) : Bool := s.length == 64 && s.toList.all isHexLower

/-- The rule, as a decision on a present value. -/
def Rule.holds : Rule → Json → Bool
  | .nonnull, .null => false
  | .nonnull, _ => true
  | .str, .str s => !s.isEmpty
  | .digest, .str s => isDigest s
  | .arr, .arr _ => true
  | .nonemptyArr, .arr xs => !xs.isEmpty
  | .arrOrNull, .arr _ => true
  | .arrOrNull, .null => true
  | .oneOf xs, .str s => xs.contains s
  | .nat, .int i => decide (0 ≤ i)
  | .bool, .bool _ => true
  | .obj, .obj _ => true
  | _, _ => false

def Rule.describe : Rule → String
  | .nonnull => "a value"
  | .str => "a non-empty string"
  | .digest => "a SHA-256 digest (64 lowercase hex)"
  | .arr => "an array"
  | .nonemptyArr => "a non-empty array"
  | .arrOrNull => "an array or an explicit null"
  | .oneOf xs => "one of " ++ String.intercalate ", " xs
  | .nat => "a natural number"
  | .bool => "a boolean"
  | .obj => "an object"

/-- A record shape: its name, its fields with rules, and its two failure codes. -/
structure Shape where
  name : String
  fields : List (String × Rule)
  absentCode : String
  formCode : String

/-- A typed refusal: the failure code, the offending field and a diagnostic. -/
structure Refusal where
  code : String
  field : String
  detail : String
  deriving Repr

def checkFields (sh : Shape) (j : Json) : List (String × Rule) → Except Refusal Unit
  | [] => .ok ()
  | (f, r) :: rest =>
    match j.get? f with
    | none => .error ⟨sh.absentCode, f, s!"{sh.name}: required field '{f}' is absent"⟩
    | some v =>
      if r.holds v then checkFields sh j rest
      else .error ⟨sh.formCode, f, s!"{sh.name}: field '{f}' must be {r.describe}"⟩

/-- Check a record against its shape: first an object, then every field in order. -/
def check (sh : Shape) (j : Json) : Except Refusal Unit :=
  match j with
  | .obj _ => checkFields sh j sh.fields
  | _ => .error ⟨sh.formCode, "", s!"{sh.name}: not an object"⟩

theorem checkFields_sound (sh : Shape) (j : Json) :
    ∀ fs : List (String × Rule), checkFields sh j fs = .ok () →
      ∀ fr ∈ fs, ∃ v, j.get? fr.1 = some v ∧ fr.2.holds v = true := by
  intro fs
  induction fs with
  | nil => intro _ fr h; cases h
  | cons hd tl ih =>
    intro h fr hmem
    obtain ⟨f, r⟩ := hd
    cases hv : j.get? f with
    | none => simp [checkFields, hv] at h
    | some v =>
      by_cases hr : r.holds v = true
      · have h' : checkFields sh j tl = .ok () := by simpa [checkFields, hv, hr] using h
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact ⟨v, hv, hr⟩
        · exact ih h' fr htl
      · simp [checkFields, hv, hr] at h

/-- A record the checker accepts carries every field of its shape, each satisfying its rule. -/
theorem check_sound (sh : Shape) (j : Json) (h : check sh j = .ok ()) :
    ∀ fr ∈ sh.fields, ∃ v, j.get? fr.1 = some v ∧ fr.2.holds v = true := by
  cases j with
  | obj kvs => exact checkFields_sound sh _ sh.fields h
  | _ => cases h

/-- A refusal names a field of the shape (or the record itself, when it is not an object). -/
theorem checkFields_refusal_field (sh : Shape) (j : Json) :
    ∀ fs : List (String × Rule), ∀ e, checkFields sh j fs = .error e → ∃ r, (e.field, r) ∈ fs := by
  intro fs
  induction fs with
  | nil => intro e h; cases h
  | cons hd tl ih =>
    intro e h
    obtain ⟨f, r⟩ := hd
    cases hv : j.get? f with
    | none =>
      simp only [checkFields, hv, Except.error.injEq] at h
      exact ⟨r, by rw [← h]; exact List.mem_cons_self⟩
    | some v =>
      by_cases hr : r.holds v = true
      · have h' : checkFields sh j tl = .error e := by simpa [checkFields, hv, hr] using h
        obtain ⟨r', hm⟩ := ih e h'
        exact ⟨r', List.mem_cons_of_mem _ hm⟩
      · simp only [checkFields, hv, hr, Bool.false_eq_true, ↓reduceIte, Except.error.injEq] at h
        exact ⟨r, by rw [← h]; exact List.mem_cons_self⟩

/-- A shape's field names, for reports. -/
def Shape.names (sh : Shape) : List String := sh.fields.map (·.1)

def strList (j : Json) (k : String) : List String :=
  ((j.getArr? k).getD []).filterMap fun
    | .str s => some s
    | _ => none

end GaiMua.Check
