import GaiMua.Engine.Server.JudgeFormal
import GaiMua.Core.Formal.K0.Kernel

/-!
# The `judge` method for AURORA-K0 (Chapter 71, Problems 7 and 8)

Expressions travel as the concrete syntax of §70.11 in JSON: an array whose first element is the constructor name and
whose remaining elements are its arguments in order — an expression as an array, a level as a number, a reference as
a string. Internal expressions for definitional equality are such an expression, `{"alias": a}`, `{"level": i}` or
`{"proj": name, "of": e}`.

* `k0_edition` — the edition digest and receipt-policy digest (§71.8).
* `k0_judge` — formation in a context under an edition (`GaiMua.K0.judgeFormation_iff`), with the refusals of
  `[GM-FML-054]`, `[GM-FML-056]`, `[GM-FML-059]` (weakening) and `[GM-FML-062]`.
* `k0_equal` — the three equality judgments, with the refusals of `[GM-FML-058]`, `[GM-FML-059]` (reductions) and
  `[GM-FML-060]`.
* `k0_replay`, `k0_identify`, `k0_coerce`, `k0_capability`, `k0_registry`, `k0_discharge`, `k0_model`,
  `k0_publish` — `[GM-FML-053]`, `[GM-FML-055]`, `[GM-FML-057]`, `[GM-FML-061]`, `[GM-FML-063]`–`[GM-FML-065]`.
-/

namespace GaiMua.JudgeK0

open Judge JudgeUniverse JudgeTre K0 Expr

def nat? : Json → Option Nat
  | .int i => if 0 ≤ i then some i.toNat else none
  | _ => none

def ref? : Json → Option String
  | .str s => some s
  | _ => none

def natKey? (j : Json) (k : String) : Option Nat := (j.get? k).bind nat?

partial def exprOf? (j : Json) : Option Expr := do
  let (c, a) ← match j with
    | .arr (.str c :: a) => some (c, a)
    | _ => none
  let e (i : Nat) : Option Expr := (a[i]?).bind exprOf?
  let n (i : Nat) : Option Nat := (a[i]?).bind nat?
  let r (i : Nat) : Option String := (a[i]?).bind ref?
  let mk (k : Nat) (v : Option Expr) : Option Expr := if a.length == k then v else none
  match c with
  | "Univ" => mk 1 (univ <$> n 0)
  | "World" => mk 1 (worldS <$> n 0)
  | "Species" => mk 1 (speciesS <$> e 0)
  | "Manif" => mk 2 (manifS <$> e 0 <*> e 1)
  | "Trans" => mk 2 (transS <$> e 0 <*> e 1)
  | "Hist" => mk 1 (histS <$> e 0)
  | "Witness" => mk 1 (witnessS <$> e 0)
  | "Id" => mk 3 (idS <$> e 0 <*> e 1 <*> e 2)
  | "CompEq" => mk 4 (compEqS <$> e 0 <*> r 1 <*> e 2 <*> e 3)
  | "var" => mk 1 (var <$> r 0)
  | "world" => mk 2 (world <$> n 0 <*> r 1)
  | "species" => mk 2 (species <$> e 0 <*> r 1)
  | "manif" => mk 5 (manif <$> e 0 <*> e 1 <*> r 2 <*> r 3 <*> r 4)
  | "transport" => mk 3 (transport <$> e 0 <*> e 1 <*> r 2)
  | "historyEmpty" => mk 1 (histEmpty <$> e 0)
  | "historyExtend" => mk 2 (histExtend <$> e 0 <*> r 1)
  | "witness" => mk 2 (witness <$> e 0 <*> r 1)
  | "refl" => mk 2 (refl <$> e 0 <*> e 1)
  | "compression" => mk 4 (compression <$> e 0 <*> r 1 <*> e 2 <*> e 3)
  | "LawBundleAdmissible" => mk 2 (lawAdm <$> n 0 <*> r 1)
  | "SpeciesPredicateAdmissible" => mk 2 (specPredAdm <$> e 0 <*> r 1)
  | "Member" => mk 3 (member <$> r 0 <*> e 1 <*> e 2)
  | "TransportAdmissible" => mk 2 (transAdm <$> e 0 <*> e 1)
  | "Equivalent" => mk 3 (equivalent <$> e 0 <*> e 1 <*> e 2)
  | "CompressionAuthorized" => mk 7 (compAuth <$> e 0 <*> e 1 <*> e 2 <*> r 3 <*> r 4 <*> r 5 <*> r 6)
  | "EventAdmissible" => mk 2 (eventAdm <$> e 0 <*> r 1)
  | _ => none

def projOf? (s : String) : Option Proj := Proj.all.find? (·.name == s)

partial def iexprOf? (j : Json) : Option IExpr :=
  match j.getStr? "alias", natKey? j "level", j.getStr? "proj" with
  | some a, _, _ => some (.alias a)
  | _, some i, _ => some (.lvl i)
  | _, _, some k => do pure (.proj (← projOf? k) (← (j.get? "of").bind iexprOf?))
  | _, _, _ => IExpr.base <$> exprOf? j

def entryOf? (j : Json) : Option Entry :=
  match j.getStr? "decl", j.getStr? "receipt" with
  | some x, _ => Entry.decl x <$> (j.get? "sort").bind exprOf?
  | _, some r => Entry.rcpt r <$> (j.get? "supports").bind exprOf?
  | _, _ => none

def ctxOf? (j : Json) : Option Ctx := match j with
  | .arr xs => xs.mapM entryOf?
  | .null => some []
  | _ => none

def editionOf? (j : Json) : Option K0Edition := do
  let rs ← ((j.getArr? "receipts").getD []).mapM fun r => do
    pure (← r.getStr? "ref", ← (r.get? "statement").bind exprOf?)
  let hs ← ((j.getArr? "histories").getD []).mapM fun h => do
    pure (← h.getStr? "head", ← (h.get? "world").bind exprOf?, ← (h.get? "species").bind exprOf?, ← h.getStr? "data")
  let as ← ((j.getArr? "aliases").getD []).mapM fun a => do
    pure (← a.getStr? "name", ← (a.get? "target").bind iexprOf?)
  pure ⟨str j "id", (natKey? j "max_level").getD 31, rs, hs, as, (natKey? j "max_steps").getD 64⟩

def withEdition (p : Json) (k : K0Edition → Json) : Json :=
  match editionOf? (sub p "edition") with
  | some ed => k ed
  | none => unknownInput "edition"

def withCtx (p : Json) (k : Ctx → Json) : Json :=
  match ctxOf? ((p.get? "context").getD .null) with
  | some Γ => k Γ
  | none => unknownInput "context"

def withExpr (p : Json) (key : String) (k : Expr → Json) : Json :=
  match (p.get? key).bind exprOf? with
  | some e => k e
  | none => unknownInput key

def bind (r : Identity.J Unit) (k : Unit → Json) : Json :=
  match r with
  | .ok () => k ()
  | .error e => reject e.code e.field e.detail

/-- `k0_judge`: formation, with the refusals of the frontend and the kernel. -/
def judgeRoute (p : Json) : Json :=
  withEdition p fun ed => withCtx p fun Γ => withExpr p "term" fun t =>
  bind (checkOpaque ((listOpt p "consulted").getD ["canonical_identifier"])) fun _ =>
  bind (match p.get? "resolve" with
    | some r => checkResolution Γ (str r "name") (str r "source") (boolOf r "insert_implicit")
    | none => .ok ()) fun _ =>
  bind (if boolOf p "weaken" then checkWeakening (p.get? "extension").isSome else .ok ()) fun _ =>
  let Γ' := match (p.get? "extension").bind entryOf? with
    | some e => Γ ++ [e]
    | none => Γ
  let E := ed.toEdition
  bind (match (p.get? "inhabits").bind exprOf? with
    | some a => checkInhabitant E Γ' t a
    | none => .ok ()) fun _ =>
  let ty := judgeFormation E Γ' t
  value (.obj [("kind", .str "Formation"), ("outcome", .str (if ty.isSome then "Holds" else "Fails")),
    ("type", match ty with | some a => .str (canonicalText a) | none => .null),
    ("context_digest", .str (contextDigest Γ')), ("subject_digest", .str (digest (canonicalText t))),
    ("edition_digest", .str ed.digest), ("receipt_policy_digest", .str ed.receiptPolicyDigest),
    ("status_effect", .str "None"), ("decided_by", .str "GaiMua.K0.judgeFormation_iff (ring R1)")])

/-- `k0_equal`: the three equality judgments, each at its own tag. -/
def equalRoute (p : Json) : Json :=
  withEdition p fun ed => withCtx p fun Γ =>
  match EqKind.ofTag? (str p "relation") with
  | none => unknownInput "relation"
  | some kind =>
  bind (match (p.getStr? "reported_kind").bind EqKind.ofTag? with
    | some rk => checkReport kind rk
    | none => .ok ()) fun _ =>
  bind (checkReductions ((listOpt p "reductions").getD [])) fun _ =>
  let E := ed.toEdition
  let out (o : String) (extra : List (String × Json)) : Json :=
    value (.obj ([("kind", .str kind.tag), ("outcome", .str o), ("edition_digest", .str ed.digest),
      ("status_effect", .str "None")] ++ extra))
  match kind with
  | .defEq => match (p.get? "left").bind iexprOf?, (p.get? "right").bind iexprOf? with
    | some l, some r =>
      let o := defEqNf ed.aliases ed.maxSteps l r
      bind (match p.getStr? "reported_outcome" with
        | some rep => checkBoundReport o rep
        | none => .ok ()) fun _ =>
      let nf (x : IExpr) : Json := match normalizeBounded ed.aliases ed.maxSteps x with
        | .done v => .str v.render
        | .aliasCycle => .str "ALIAS_CYCLE"
        | .unsupported => .str "UNSUPPORTED_PROJECTION"
        | .boundExceeded => .str "REDUCTION_BOUND_EXCEEDED"
      out o.tag [("left_normal_form", nf l), ("right_normal_form", nf r),
        ("decided_by", .str "GaiMua.K0.defEqNf_accept, GaiMua.K0.notEqual_sound (ring R1)")]
    | _, _ => unknownInput "left/right"
  | .witEq => withExpr p "left" fun t => withExpr p "right" fun u => withExpr p "type" fun a =>
    if judgeWitEq E Γ t u a (str p "receipt") then out "Holds" [("decided_by", .str "GaiMua.K0.judgeWitEq_sound (ring R1)")]
    else out "Unknown" [("reason", .str "the exact receipt is not in the context; the external adapter decides with it")]
  | .compEq => withExpr p "left" fun t => withExpr p "right" fun u => withExpr p "type" fun a =>
    if judgeCompEq E Γ t u a (str p "witness") then out "Holds" [("decided_by", .str "GaiMua.K0.judgeCompEq_sound (ring R1)")]
    else out "Unknown" [("reason", .str "a compression candidate until its side condition binds")]

def obligationJson (o : Obligation) : Json :=
  .obj [("obligation_id", .str o.id), ("target", .str o.target),
    ("kind", .str (match o.kind with | .metatheory => "Metatheory" | .model => "Model")), ("status", .str o.status),
    ("required_evidence", .arr (o.required.map Json.str)),
    ("supplied", .arr (o.supplied.map fun (k, v) => Json.obj [("evidence", .str k), ("pointer", .str v)])),
    ("note", .str o.note)]

def route71? (p : Json) : Option Json :=
  match str p "judgment" with
  | "k0_edition" => some (withEdition p fun ed => value (.obj [("edition_digest", .str ed.digest),
      ("receipt_policy_digest", .str ed.receiptPolicyDigest)]))
  | "k0_judge" => some (judgeRoute p)
  | "k0_equal" => some (equalRoute p)
  | "k0_replay" => some (withEdition p fun ed => bind (checkEdition (str p "sealed_edition_digest") ed.digest) fun _ =>
      judgeRoute p)
  | "k0_identify" => some (withExpr p "left" fun l => withExpr p "right" fun r => ofJ (checkIdentify l r))
  | "k0_coerce" => some (ofJ (checkCoercion (natOf p "from") (natOf p "to")))
  | "k0_capability" => some (bind (checkCapability (str p "operation")) fun _ =>
      value (.obj [("fragments", .arr (fragments.map Json.str)), ("unsupported", .arr (unsupportedOps.map Json.str))]))
  | "k0_registry" => some (value (.obj [("obligations", .arr (registry.map obligationJson)),
      ("receipt_fields", .arr (receiptFields.map Json.str))]))
  | "k0_discharge" => some (ofJ (checkDischarge (str p "obligation") (strs p "evidence") (strs p "receipt")))
  | "k0_model" => some (ofJ (checkModelReading (str p "reading")))
  | "k0_publish" => some (ofJ (checkPublished (strs p "statements")))
  | _ => none

def judgments : List String :=
  ["k0_edition", "k0_judge", "k0_equal", "k0_replay", "k0_identify", "k0_coerce", "k0_capability", "k0_registry",
   "k0_discharge", "k0_model", "k0_publish"]

def routeAll (p : Json) (kernelHash : String) (authorities : List String) : Json :=
  (route71? p).getD (JudgeFormal.routeAll p kernelHash authorities)

end GaiMua.JudgeK0
