module

public import GaiMua.Core.Language.Lexicon

/-!
# Chapter 49: notation — the typed tree, profiles, round trips, loss records

* **The authoritative tree** (`[GM-GML-048]`–`[GM-GML-050]`). An expression is its typed syntax tree (`Tree`); a
  surface string is not authoritative. The profile's reference parser (`parse`, precedence climbing over the
  profile's operator table) is part of ring R1; a second parser in ring R2 (`Engine.ShuntingYard`) parses
  independently, and the two trees either agree or the input is quarantined with the divergence (`checkParsers`).
  Raw text introduces no rule, macro authority, import or activation.
* **Printing and profiles** (`[GM-GML-051]`–`[GM-GML-054]`, `[GM-GML-067]`, `[GM-GML-069]`). A print declares its
  environment; the printer (`print`) inserts the parentheses the profile requires, and the syntax round trip is
  checked by reparsing (`syntaxRoundTrip`, proved on the worked examples by the kernel). A profile declares the
  twenty items, its layering resolution, its label and recovery target; notation crossing a boundary carries its
  profile.
* **Round trips** (`[GM-GML-055]`–`[GM-GML-058]`). The seven contracts are distinct values and none stands for
  another; exact reproduction needs the retained source; ambiguity within budget returns the candidates, beyond it
  is denied; a partial profile declares its frontier.
* **Loss records** (`[GM-GML-059]`–`[GM-GML-062]`). An omitting print emits one entry per omitted category with
  distinction, reason, condition and recoverability; composition keeps every inherited entry and never upgrades its
  recoverability (`compose_sound`); fidelity, unique elaboration and information equivalence are refused against a
  recorded loss; a normalisation is declared and recorded.
* **Unicode and surfaces** (`[GM-GML-063]`–`[GM-GML-066]`, `[GM-GML-068]`). Confusable identifiers are not merged and a
  printer selects no colliding glyph (skeletons of `Lexicon`); a visually carried distinction has a structural channel
  or a declared loss; an invisible or bidirectional control is denied with its position and an accessible
  description (`scanControls_sound`); equal printings are not identity; an accepted alternative does not satisfy the
  denied request.
-/

@[expose] public section

namespace GaiMua.Language.Notation

open Check Identity Universe

/-! ## §49.1 The typed tree, the reference parser and printer -/

inductive Tree where
  | atom (name : String)
  | app (op : String) (lhs rhs : Tree)
  deriving DecidableEq, Repr

inductive Assoc where
  | left | right | none_
  deriving DecidableEq, Repr

/-- The operator table of a profile: symbol, precedence, associativity. -/
abbrev Table := List (String × Nat × Assoc)

inductive Token where
  | ident (s : String)
  | op (s : String)
  | lparen | rparen
  deriving DecidableEq, Repr

def opInfo (t : Table) (o : String) : Option (Nat × Assoc) := t.lookup o

/-- Precedence climbing: the reference parser of the profile. Returns the tree and the remaining tokens. -/
def parseExpr (t : Table) : Nat → Nat → List Token → Option (Tree × List Token)
  | 0, _, _ => none
  | fuel + 1, minPrec, ts => do
    let (lhs, rest) ← parsePrimary t fuel ts
    climb t fuel minPrec lhs rest
where
  parsePrimary (t : Table) : Nat → List Token → Option (Tree × List Token)
    | 0, _ => none
    | _, .ident s :: rest => some (.atom s, rest)
    | fuel + 1, .lparen :: rest => do
      let (e, rest') ← parseExpr t fuel 0 rest
      match rest' with
      | .rparen :: r => some (e, r)
      | _ => none
    | _, _ => none
  climb (t : Table) : Nat → Nat → Tree → List Token → Option (Tree × List Token)
    | 0, _, _, _ => none
    | fuel + 1, minPrec, lhs, .op o :: rest =>
      match opInfo t o with
      | some (p, a) =>
        if p < minPrec then some (lhs, .op o :: rest)
        else do
          let next := match a with | .right => p | _ => p + 1
          let (rhs, rest') ← parseExpr t fuel next rest
          -- a non-associative operator may not be followed by an operator of the same precedence
          match a, rest' with
          | .none_, .op o' :: _ =>
            if (opInfo t o').map (·.1) == some p then none else climb t fuel minPrec (.app o lhs rhs) rest'
          | _, _ => climb t fuel minPrec (.app o lhs rhs) rest'
      | none => none
    | _, _, lhs, ts => some (lhs, ts)

/-- Parse a whole token list: a tree, or nothing (no parse). -/
def parse (t : Table) (ts : List Token) : Option Tree :=
  match parseExpr t (4 * ts.length + 4) 0 ts with
  | some (e, []) => some e
  | _ => none

/-- The printer: the operator table decides where parentheses are required. -/
def print (t : Table) : Tree → List Token
  | .atom s => [.ident s]
  | .app o l r =>
    let (p, a) := (opInfo t o).getD (0, .none_)
    let needs (side : Bool) (c : Tree) : Bool := match c with
      | .atom _ => false
      | .app o' _ _ =>
        let p' := ((opInfo t o').getD (0, .none_)).1
        p' < p || (p' == p && (a == .none_ || (side && a == .right) || (!side && a == .left)))
    let wrap (b : Bool) (ts : List Token) : List Token := if b then .lparen :: ts ++ [.rparen] else ts
    wrap (needs true l) (print t l) ++ [.op o] ++ wrap (needs false r) (print t r)

/-- The syntax round trip: printing then parsing returns the tree (exact tree equality, the profile's relation). -/
def syntaxRoundTrip (t : Table) (e : Tree) : Bool := parse t (print t e) == some e

/-- The authoritative representation is the tree; a judgment on a surface string alone is refused. -/
@[gaimua_req "GM-GML-048"]
def authoritative (representation : String) : J Unit :=
  req (representation == "typed-syntax-tree") "F-NOT-SURFACE-AUTHORITATIVE" "representation"
    "the authoritative representation is the typed syntax tree, not a surface string"

/-- Two parsers agree on the canonical tree, or the input is quarantined with the divergence. -/
@[gaimua_req "GM-GML-049"]
def checkParsers (a b : Option Tree) : J Tree :=
  match a, b with
  | some x, some y => if x == y then .ok x else refuse "F-NOT-PARSER-DIVERGENCE" "parse"
      "the two parsers disagree: the input is quarantined and the divergence emitted; neither parser is preferred"
  | none, none => refuse "F-NOT-PARSER-DIVERGENCE" "parse" "neither parser parses the input"
  | _, _ => refuse "F-NOT-PARSER-DIVERGENCE" "parse"
      "one parser parses the input and the other does not: quarantined with the divergence"

/-- An accepted tree is the result of both parsers. -/
@[gaimua_req "GM-GML-049"]
theorem checkParsers_sound (a b : Option Tree) (t : Tree) (h : checkParsers a b = .ok t) : a = some t ∧ b = some t := by
  unfold checkParsers at h
  split at h
  · rename_i x y
    split at h
    · rename_i he; cases h; exact ⟨rfl, by rw [beq_iff_eq.mp he]⟩
    · simp [refuse] at h
  · simp [refuse] at h
  · simp [refuse] at h

/-- What raw text may not introduce. -/
@[gaimua_req "GM-GML-050"]
def fromRawText (introduces : String) : J Unit :=
  req (!["formation-rule", "inference-rule", "macro-authority", "import", "activation"].contains introduces)
    "F-NOT-TEXT-INJECTION" "text" s!"raw text does not introduce a {introduces}"

/-! ## §49.2, §49.3 Environment and profiles -/

def environment : List String := ["world", "language", "context", "binders", "profile", "ambiguity_budget"]

@[gaimua_req "GM-GML-051"]
def checkPrintEnvironment (env : List (String × String)) (basis : String) : J Unit := do
  req (environment.all fun k => (env.lookup k).any (!·.isEmpty)) "F-NOT-UNDECLARED-ENVIRONMENT" "environment"
    "a print declares its world, language, context, binders, profile and ambiguity budget"
  req (basis == "declaration") "F-NOT-UNDECLARED-ENVIRONMENT" "license"
    "the producibility of a string does not license the compression"

/-- The twenty items a profile declares (§49.3). -/
def profileItems : List String :=
  ["world-compatibility", "language-compatibility", "lexical-forms", "token-boundaries", "whitespace",
   "precedence", "associativity", "grouping", "fixities", "layout", "qualified-names", "binder-syntax",
   "implicit-arguments", "overload-policy", "unprinted-coercions", "unicode-policy", "confusable-policy",
   "accessibility", "fidelity-class", "ambiguity-budget"]

def recoveryTargets : List String := ["exact-syntax", "normalised-tree", "renaming-class", "candidate-set"]

@[gaimua_req "GM-GML-052" "GM-GML-053"]
def checkProfile (label : String) (items : List String) (layers : Nat) (resolution recoveryTarget : String) :
    J Unit := do
  req (profileItems.all items.contains) "F-NOT-SILENT-LAYERING" "items" "a profile declares every item of the fixed list"
  req (layers ≤ 1 || !resolution.isEmpty) "F-NOT-SILENT-LAYERING" "layering"
    "silent precedence between profiles creates an undeclared language"
  req (!label.isEmpty && recoveryTargets.contains recoveryTarget) "F-NOT-PROFILE-GUESSED" "label"
    "a profile has a stable label and declares its recovery target"

/-- A profile is identified by its label, never guessed from appearance; a structural target does not promise exact
source. -/
@[gaimua_req "GM-GML-053"]
def identifyProfile (basis : String) (target claim : String) : J Unit := do
  req (basis == "label") "F-NOT-PROFILE-GUESSED" "profile" "a profile is not inferred from typographic appearance"
  req (claim != "exact-source" || target == "exact-syntax") "F-NOT-RECOVERY-OVERPROMISED" "recovery_target"
    "a profile promising structural recovery does not promise exact source restoration"

/-- Notation crossing a boundary carries its profile; without a compatible one it is opaque or denied. -/
@[gaimua_req "GM-GML-054"]
def receive (carried : Option String) (compatible : List String) (action : String) : J Unit :=
  match carried with
  | some p => req (compatible.contains p || action == "uninterpreted" || action == "deny") "F-NOT-PROFILE-GUESSED"
      "profile" "the receiver has no compatible profile: the notation is left uninterpreted or denied"
  | none => req (action == "uninterpreted" || action == "deny") "F-NOT-PROFILE-GUESSED" "profile"
      "a profile is not inferred from familiar glyphs"

/-! ## §49.4 Round trips -/

def contracts : List String :=
  ["source-exact", "code-point-exact", "token-exact", "syntax", "binding", "alpha", "profile-equivalent"]

@[gaimua_req "GM-GML-055"]
def claimContract (provided claimed : String) : J Unit := do
  req (contracts.contains provided) "F-NOT-CONTRACT-SUBSTITUTED" "contract" "a guarantee names one of the seven contracts"
  req (provided == claimed) "F-NOT-CONTRACT-SUBSTITUTED" "contract"
    s!"a {provided} round trip is not a {claimed} round trip"

@[gaimua_req "GM-GML-056"]
def exactReproduction (sourceRetained : Bool) (basis : String) : J Unit :=
  req (sourceRetained && basis == "retained-source") "F-NOT-RECOVERY-OVERPROMISED" "source"
    "exact reproduction needs the retained source; a structural guarantee gives no surface-level one"

/-- More than one candidate within the budget returns the candidate set; beyond the budget the parse is denied. -/
@[gaimua_req "GM-GML-057"]
def resolveCandidates (candidates budget : Nat) (returned : String) : J Unit :=
  req (if candidates ≤ 1 then returned == "unique" || returned == "none"
       else if candidates ≤ budget then returned == "candidate-set"
       else returned == "denied") "F-NOT-AMBIGUITY-RESOLVED" "candidates"
    "ambiguity within budget returns the candidates; beyond it, the parse is denied, never resolved by preference"

@[gaimua_req "GM-GML-058"]
def beyondFrontier (frontier : Option String) (claimedRecoverable : List String) (lossRecorded : List String) :
    J Unit := do
  req frontier.isSome "F-NOT-FRONTIER-EXCEEDED" "frontier" "a partially reversible profile declares its recovery frontier"
  req (claimedRecoverable.all fun x => !lossRecorded.contains x) "F-NOT-FRONTIER-EXCEEDED" "claim"
    "information beyond the frontier is in a loss record or an attached source artifact, not recoverable"

/-! ## §49.5 Loss records -/

def lossCategories : List String :=
  ["namespace-qualification", "type-arguments", "coercions", "source-locations", "comments-whitespace",
   "unicode-normalisation", "glyph-variants", "binder-renaming", "layout", "provenance", "annotations", "aliases",
   "inaccessible-distinctions", "unresolved-alternatives", "context-dependencies"]

inductive Recovery where
  | unavailable | conditional | guaranteed
  deriving DecidableEq, Repr

def Recovery.rank : Recovery → Nat
  | .unavailable => 0 | .conditional => 1 | .guaranteed => 2

structure Loss where
  category : String
  distinction : String
  reason : String
  condition : String
  recovery : Recovery
  deriving DecidableEq, Repr

@[gaimua_req "GM-GML-059"]
def checkLossRecord (omitted : List String) (record : List Loss) : J Unit := do
  req (omitted.all fun c => record.any (·.category == c)) "F-NOT-LOSS-ABSENT" "loss_record"
    "an omitting print emits one entry per omitted category"
  req (record.all fun l => lossCategories.contains l.category && !l.distinction.isEmpty && !l.reason.isEmpty &&
      (l.recovery == .unavailable || !l.condition.isEmpty)) "F-NOT-LOSS-ABSENT" "loss_record"
    "each entry names the distinction, the reason, the recovery condition and the recoverability"

/-- A composed record keeps every inherited entry, its recoverability never upgraded. -/
@[gaimua_req "GM-GML-060"]
def compose (inherited composed : List Loss) : J Unit :=
  req (inherited.all fun l => composed.any fun m => m.category == l.category && m.distinction == l.distinction &&
      m.recovery.rank ≤ l.recovery.rank) "F-NOT-LOSS-UPGRADED" "loss_record"
    "a later transformation does not drop an inherited loss or upgrade its recoverability"

/-- Every inherited loss is in the composed record, with a recovery no stronger than before. -/
@[gaimua_req "GM-GML-060"]
theorem compose_sound (i c : List Loss) (h : compose i c = .ok ()) :
    ∀ l ∈ i, ∃ m ∈ c, m.category = l.category ∧ m.recovery.rank ≤ l.recovery.rank := by
  intro l hl
  have := List.all_eq_true.mp (req_ok h) l hl
  obtain ⟨m, hm, hmc⟩ := List.any_eq_true.mp this
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmc
  exact ⟨m, hm, hmc.1.1, hmc.2⟩

/-- The claims a recorded loss forbids. -/
@[gaimua_req "GM-GML-061"]
def claimAgainst (claim : String) (record : List Loss) : J Unit :=
  let forbids : String → Bool := fun c => match claim with
    | "exact-fidelity" => ["comments-whitespace", "binder-renaming", "unicode-normalisation", "glyph-variants",
        "source-locations"].contains c
    | "unique-elaboration" => c == "unresolved-alternatives"
    | "information-equivalence" => c == "inaccessible-distinctions"
    | _ => false
  req (!record.any (forbids ·.category)) "F-NOT-FIDELITY-CLAIMED" "claim" s!"{claim} is refused against the recorded loss"

/-- A normalisation is declared by the profile and recorded, unless the source contract already identifies
normalised sequences; it is no general repair. -/
@[gaimua_req "GM-GML-062"]
def normalise (declared : Bool) (recorded sourceIdentifies : Bool) (purpose : String) : J Unit :=
  req (declared && (recorded || sourceIdentifies) && purpose != "repair") "F-NOT-NORMALIZATION-UNDECLARED" "normalisation"
    "a normalisation is declared and recorded, and is not a general repair"

/-! ## §49.6 Unicode and surfaces -/

/-- Merging identifiers: only identical code-point sequences are one identifier. -/
@[gaimua_req "GM-GML-063"]
def mergeIdentifiers (a b : String) : J Unit :=
  req (a == b) "F-NOT-CONFUSABLE-MERGED" "identifier"
    (if Lexicon.skeleton a == Lexicon.skeleton b then "confusable identifiers are not merged" else "distinct identifiers")

@[gaimua_req "GM-GML-063"]
def selectGlyph (glyph : String) (active : List String) : J Unit :=
  req (!active.any fun t => t != glyph && Lexicon.skeleton t == Lexicon.skeleton glyph) "F-NOT-GLYPH-COLLISION" "glyph"
    s!"the glyph {glyph} collides with an active token"

@[gaimua_req "GM-GML-064"]
def visualDistinction (structuralChannel : Bool) (lossDeclared : Bool) : J Unit :=
  req (structuralChannel || lossDeclared) "F-NOT-CHANNEL-ABSENT" "rendering"
    "a distinction carried only by colour, weight, slant, position or shape has a structural channel or a declared loss"

/-- The prohibited invisible and bidirectional controls, with an accessible description. -/
def controlName (c : Nat) : Option String :=
  if c == 0x00AD then some "SOFT HYPHEN"
  else if 0x200B ≤ c && c ≤ 0x200D then some "ZERO WIDTH SPACE, NON-JOINER OR JOINER"
  else if c == 0x200E || c == 0x200F then some "LEFT-TO-RIGHT OR RIGHT-TO-LEFT MARK"
  else if 0x202A ≤ c && c ≤ 0x202E then some "BIDIRECTIONAL EMBEDDING OR OVERRIDE"
  else if 0x2060 ≤ c && c ≤ 0x2064 then some "WORD JOINER OR INVISIBLE OPERATOR"
  else if 0x2066 ≤ c && c ≤ 0x2069 then some "BIDIRECTIONAL ISOLATE"
  else if c == 0xFEFF then some "ZERO WIDTH NO-BREAK SPACE"
  else none

/-- The first prohibited control and its position, if any. -/
def firstControl (s : String) : Option (Nat × Nat × String) :=
  ((s.toList.zipIdx).find? fun (c, _) => (controlName c.toNat).isSome).bind fun (c, i) =>
    (controlName c.toNat).map (i, c.toNat, ·)

@[gaimua_req "GM-GML-065"]
def scanControls (s : String) : J Unit :=
  match firstControl s with
  | some (i, cp, name) => refuse "F-NOT-INVISIBLE-ADMITTED" s!"position {i}" s!"U+{String.ofList (Nat.toDigits 16 cp)} {name}"
  | none => .ok ()

/-- An accepted surface contains no invisible or bidirectional control character. -/
@[gaimua_req "GM-GML-065"]
theorem scanControls_sound (s : String) (h : scanControls s = .ok ()) : firstControl s = none := by
  unfold scanControls at h
  split at h
  · simp [refuse] at h
  · assumption

@[gaimua_req "GM-GML-066"]
def fromEqualPrintings (judgment : String) : J Unit :=
  refuse "F-NOT-SURFACE-AS-IDENTITY" "judgment" s!"equal printings support no {judgment}"

/-! ## §49.7, §49.8 Declarations, denial, migration -/

@[gaimua_req "GM-GML-067"]
def checkDeclaration (budget : Option Nat) (exactSourcePolicy : String) (accessibility : List String)
    (propositionBearing : Bool) (claimArtifact : String) : J Unit :=
  req (budget.isSome && !exactSourcePolicy.isEmpty && !accessibility.isEmpty &&
      (!propositionBearing || !claimArtifact.isEmpty)) "F-NOT-UNDECLARED-ENVIRONMENT" "declaration"
    "a notation declaration carries its ambiguity budget, exact-source policy and accessibility renderings, and a proposition-bearing one its claim artifact"

/-- A denial names its failed component; an accepted alternative is a new request, not the original. -/
@[gaimua_req "GM-GML-068"]
def satisfies (original accepted : String) (failedComponent : String) : J Unit := do
  req (!failedComponent.isEmpty) "F-NOT-ALTERNATIVE-AS-GRANT" "denial" "a denial names the failed contract component"
  req (original == accepted) "F-NOT-ALTERNATIVE-AS-GRANT" "alternative"
    s!"accepting {accepted} does not satisfy the request for {original}"

@[gaimua_req "GM-GML-069"]
def migrateProfile (changedInterpretations newLosses review : List String) (altersParsing : Bool)
    (identified : Bool) : J Unit :=
  req (!altersParsing || identified) "F-NOT-MIGRATION-SILENT" "migration"
    s!"the profile change identifies its changed interpretations ({changedInterpretations.length}), new losses ({newLosses.length}) and expressions for review ({review.length})"

namespace Example

/-- The fixture profile: `+` left-associative at 1, `*` left at 2, `^` right at 3, `=` non-associative at 0. -/
def table : Table := [("+", 1, .left), ("*", 2, .left), ("^", 3, .right), ("=", 0, .none_)]

def a := Tree.atom "a"
def b := Tree.atom "b"
def c := Tree.atom "c"

/-- `a + b * c` parses as `a + (b * c)`; `a ^ b ^ c` as `a ^ (b ^ c)`; `a = b = c` does not parse. -/
theorem parses : parse table [.ident "a", .op "+", .ident "b", .op "*", .ident "c"] = some (.app "+" a (.app "*" b c)) ∧
    parse table [.ident "a", .op "^", .ident "b", .op "^", .ident "c"] = some (.app "^" a (.app "^" b c)) ∧
    parse table [.ident "a", .op "=", .ident "b", .op "=", .ident "c"] = none := by decide

/-- The printer brackets `(a + b) * c` and `(a ^ b) ^ c`, and the syntax round trip holds. -/
@[gaimua_req "GM-GML-055" "GM-GML-051"]
theorem round_trips : syntaxRoundTrip table (.app "*" (.app "+" a b) c) = true ∧
    syntaxRoundTrip table (.app "^" (.app "^" a b) c) = true ∧ syntaxRoundTrip table (.app "+" (.app "+" a b) c) = true ∧
    print table (.app "*" (.app "+" a b) c) = [.lparen, .ident "a", .op "+", .ident "b", .rparen, .op "*", .ident "c"] := by
  decide

end Example

end GaiMua.Language.Notation
