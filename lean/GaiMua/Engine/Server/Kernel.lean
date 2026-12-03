import Lean
import Lean.Replay
import GaiMua.Core.Bytes.Frame
import GaiMua.Core.Formal.TrustedBase
import GaiMua.Engine.Server.JudgeContracts
import GaiMua.Core.Resource
import GaiMua.Engine.Method.Substitute
import GaiMua.Engine.Server.JudgeMethod
import GaiMua.Engine.Server.JudgeUniverse
import GaiMua.Engine.Server.JudgeTre
import GaiMua.Engine.Server.JudgeLanguage
import GaiMua.Engine.Server.JudgeFormal
import GaiMua.Engine.Server.JudgeCognition
import GaiMua.Engine.Server.JudgeRounds
import GaiMua.Core.Method.Literature
import GaiMua.Core.Method.Scope
import GaiMua.Core.Method.CostModels
import GaiMua.Engine.Attack.Step
import GaiMua.Engine.Attack.Index
import GaiMua.Core.Discover.World

/-!
# The kernel service `gaimua-kernel` (BUILD-SOFTWARE §2.3; §38.10, Chapter 69)

A long-running process that loads the pinned environment once and answers JSON-RPC 2.0 requests, one RFC 8785
canonical JSON document per line on standard input, one per line on standard output. M0 implements two methods:

* `info` — the kernel identity, the library snapshot, the admitted axioms and the kernel consistency hash;
* `check` — a statement and a proof, each one Lean term, with a declared reduction budget. The pair is elaborated in
  the warm environment, every declaration the elaboration added is replayed through the kernel from the base
  environment (so the verdict does not rest on the elaborator, a tactic or the environment the elaborator built),
  the checked theorem's type is compared with the separately recorded statement, and the axiom closure is
  computed on the kernel's own environment.

The elaborator and the tactics are untrusted (ring R2): they only propose a term. The kernel replay and the axiom
closure are the judgment. Each request starts from the same base environment, so the answer to a request does not
depend on the requests before it. Every result carries the five judgments of Chapter 69 separately
(`[GM-FML-024]`), the world identity, the kernel consistency hash and the licence grade (`[GM-TRE-049]`).
-/

open Lean

namespace GaiMua.Kernel

/-- The methods of the protocol; those not yet implemented answer with an error that says so. -/
def implemented : List String :=
  ["info", "check", "judge", "method.library", "method.gap", "method.check", "method.closure", "tactic.step",
   "index.resolve", "index.premises", "world.admit"]
def planned : List (String × String) := [("layer", "M2"), ("certify", "M2"), ("audit", "M1"), ("replay", "M3")]

def protocol : String := "gaimua-kernel/1"
def worldId : String := "gaimua-kernel/pinned-environment"
def maxHeartbeatsCeiling : Int := 50000000

structure State where
  env : Environment
  imports : Array Name
  info : Json
  hash : String
  fingerprint : String
  /-- the pinned authority public keys (hex), part of the environment identity -/
  authorities : List String := []

def jstr (xs : List String) : Json := .arr (xs.map Json.str)

/-! ## Identity of the kernel and of the library snapshot -/

def hex64 (x : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  String.ofList (List.replicate (16 - s.length) '0') ++ s

/-- An order-independent fingerprint of the constants of the environment: their number and the wrapping sum of the
mixed structural hashes of name and type. Equal environments give equal fingerprints. -/
def constantsFingerprint (env : Environment) : Nat × String := Id.run do
  let mut n := 0
  let mut acc : UInt64 := 0
  for (name, ci) in env.constants.map₁.toList do
    n := n + 1
    acc := acc + mixHash (hash name) (hash ci.type)
  return (n, hex64 acc)

def sha256File (p : System.FilePath) : IO String := do
  return Hex.encode (Sha256.hash (← IO.FS.readBinFile p))

/-- SHA-256 over the sorted (module, olean digest) pairs of the `GaiMua` modules in the environment. -/
def gaimuaOleans (env : Environment) : IO String := do
  let mods := env.header.moduleNames.filter fun m => (`GaiMua).isPrefixOf m
  let mut lines : Array String := #[]
  for m in mods.qsort Name.lt do
    let p ← findOLean m
    lines := lines.push s!"{m} {← sha256File p}"
  return Hex.encode (Sha256.hash (String.intercalate "\n" lines.toList).toUTF8)

def buildInfo (env : Environment) (imports : Array Name) (mathlibRev : String) (authorities : List String := []) :
    IO (Json × String × String) := do
  let exe ← sha256File (← IO.appPath)
  let (count, fp) := constantsFingerprint env
  let oleans ← gaimuaOleans env
  let body := Json.obj [
    ("protocol", .str protocol),
    ("kernel", .obj [("lean_version", .str Lean.versionString), ("lean_githash", .str Lean.githash),
      ("toolchain", .str TrustedBase.leanToolchain), ("executable_sha256", .str exe)]),
    ("library", .obj [("imports", jstr (imports.toList.map toString)), ("mathlib_rev", .str mathlibRev),
      ("modules", .int env.header.moduleNames.size), ("constants", .int count), ("constants_fingerprint", .str fp),
      ("gaimua_oleans_sha256", .str oleans)]),
    ("admitted_axioms", jstr TrustedBase.admittedAxioms),
    ("authority_keys", jstr authorities),
    ("resource_envelope", .arr (Resource.envelope.map fun (n, b, w) =>
      .obj [("name", .str n), ("bound", .int b), ("grows", .str w)])),
    ("methods", jstr implemented),
    ("judgments", jstr (JudgeMath.judgments ++ JudgeContracts.judgments ++ JudgeMethod.judgments ++
      JudgeRounds.judgments ++ JudgeUniverse.judgments ++ JudgeTre.judgments ++
      JudgeLanguage.judgments ++ JudgeFormal.judgments ++ JudgeK0.judgments ++ JudgeAurora.judgments ++ JudgeCycle.judgments ++ JudgeSearch.judgments ++ JudgeRunner.judgments ++ JudgeReview.judgments ++ JudgeCognition.judgments)),
    ("planned_methods", .arr (planned.map fun (m, ms) => .obj [("method", .str m), ("milestone", .str ms)]))]
  let h := match Frame.jcsDigest "GAI-MUA/JCS/KERNEL-ENVIRONMENT/v1" "gaimua.kernel.environment/v1" body with
    | .ok d => d.hex
    | .error e => "unavailable: " ++ e.code
  return (body, h, fp)

/-! ## The axiom closure on the kernel's environment -/

partial def closure (env : Kernel.Environment) (seen : IO.Ref NameSet) (acc : IO.Ref NameSet) (n : Name) : IO Unit := do
  if (← seen.get).contains n then return
  seen.modify (·.insert n)
  match env.find? n with
  | some (.axiomInfo _) => acc.modify (·.insert n)
  | some ci =>
    let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[])
    let deps := match ci with
      | .inductInfo v => deps ++ v.ctors.toArray
      | _ => deps
    for d in deps do closure env seen acc d
  | none => pure ()

def axiomsOf (env : Kernel.Environment) (n : Name) : IO (List Name) := do
  let seen ← IO.mkRef ({} : NameSet)
  let acc ← IO.mkRef ({} : NameSet)
  closure env seen acc n
  return (← acc.get).toList.mergeSort (fun a b => Name.lt a b || a == b)

/-- The failure code of an axiom outside the admitted set. -/
def axiomCode (a : Name) : String :=
  let s := a.toString
  if s == "sorryAx" then "F-AXM-ADMITTED-STEP"
  else if s == "Lean.ofReduceBool" || s == "Lean.ofReduceNat" || s == "Lean.trustCompiler" ||
      a.components.any (fun c => c.toString == "_native") then "F-AXM-NATIVE-EVALUATION"
  else "F-AXM-AXIOM-OUTSIDE-SET"

/-! ## Results -/

structure Judgments where
  kernelAcceptance : String := "NotRun"
  axiomClosure : String := "NotRun"
  axioms : List String := []

def Judgments.toJson (j : Judgments) : Json := .obj [
  ("kernel_acceptance", .str j.kernelAcceptance),
  ("axiom_closure", .obj [("state", .str j.axiomClosure), ("axioms", jstr j.axioms),
    ("complete", .bool (j.axiomClosure != "NotRun"))]),
  ("same_code_replay", .str "NotRun"), ("independent_replay", .str "NotRun"), ("authenticity", .str "NotRun")]

def result (st : State) (outcome : Json) (j : Judgments) (holds : Json) : Json := .obj [
  ("outcome", outcome), ("judgments", j.toJson),
  ("world", .obj [("id", .str worldId), ("version", .str st.fingerprint)]),
  ("licence", .obj [("grade", .str "S0"),
    ("cap", .str "no independent replay (Chapter 69); S1 and S2 are not available in 1.0.0")]),
  ("holds_on", holds)]

def rejection (code detail : String) : Json :=
  .obj [("tag", .str "Rejection"), ("code", .str code), ("detail", .str detail)]

def nothingConcluded : Json := .obj [("site", .str "none"), ("note", .str "nothing is concluded")]

/-! ## `check` -/

def isIdent (s : String) : Bool :=
  !s.isEmpty && s.all fun c => c.isAlphanum || c == '_' || c == '.'

def errorsOf (msgs : MessageLog) : IO (List String) := do
  let mut out := []
  for m in msgs.toList do
    if m.severity == .error then out := out ++ [← m.toString]
  return out

/-- The two declarations of a request; every other declaration the request adds is auxiliary to them. -/
def rpcOwners : List Name := [`GaiMuaRpc.statement, `GaiMuaRpc.target]

/-- Target fidelity up to the auxiliary declarations that elaboration abstracts out of a declaration, and nothing
else. The statement is elaborated as a definition, and a definition has the proofs inside it abstracted into
auxiliary theorems named after it (the `Nat.AtLeastTwo` proof inside a literal `2 : ℝ` becomes
`GaiMuaRpc.statement._proof_1`), while the type of the checked theorem keeps the same proof inline; so the two differ
in those constants even when they are the same proposition. An auxiliary declaration is one the request itself
added (`aux`) other than the two owners; it is replaced by its value (delta, a definitional equality), recursively,
and everything else is compared as it stands. Equal normal forms are definitionally equal, so the proof proves the
recorded statement; nothing of the pinned environment is unfolded. -/
def normAux (env : Kernel.Environment) (aux : Name → Bool) : Nat → Expr → Expr
  | 0, e => e
  | fuel + 1, e => e.replace fun
    | .const n us =>
      if aux n && !rpcOwners.contains n then
        match env.find? n with
        | some (.thmInfo t) => some (normAux env aux fuel (t.value.instantiateLevelParams t.levelParams us))
        | some (.defnInfo d) => some (normAux env aux fuel (d.value.instantiateLevelParams d.levelParams us))
        | _ => none
      else none
    | _ => none

/-- The fuel of `normAux`: auxiliary declarations nested this deep are compared by name. -/
def auxDepth : Nat := 8

def check (st : State) (params : Json) : IO Json := do
  let some stmt := params.getStr? "statement"
    | return result st (rejection "F-KFC-UNPARSED-DECLARED" "params.statement is required") {} nothingConcluded
  let some proof := params.getStr? "proof"
    | return result st (rejection "F-KFC-UNPARSED-DECLARED" "params.proof is required") {} nothingConcluded
  let some hb := params.getInt? "heartbeats"
    | return result st (rejection "F-AXM-BUDGET-ABSENT" "a check runs only under a declared heartbeat budget") {}
        nothingConcluded
  if hb ≤ 0 || hb > maxHeartbeatsCeiling then
    return result st (rejection "F-AXM-BUDGET-ABSENT" s!"heartbeats must lie in [1, {maxHeartbeatsCeiling}]") {}
      nothingConcluded
  let opens := ((params.getArr? "opens").getD []).filterMap fun
    | .str s => some s
    | _ => none
  if opens.any (!isIdent ·) then
    return result st (rejection "F-KFC-UNPARSED-DECLARED" "params.opens holds namespace names only") {}
      nothingConcluded
  -- each input must be exactly one term: no further command can ride along
  for (what, src) in [("statement", stmt), ("proof", proof)] do
    if let .error e := Parser.runParserCategory (← GaiMua.Attack.scopedEnv st.env opens) `term src then
      return result st (rejection "F-KFC-UNPARSED-DECLARED" s!"the {what} is not one Lean term: {e}") {}
        nothingConcluded
  let openLine := if opens.isEmpty then "" else "open " ++ String.intercalate " " opens ++ " in\n"
  let src := s!"set_option maxHeartbeats {hb} in\n{openLine}def GaiMuaRpc.statement : Prop := (\n{stmt}\n)\n" ++
    s!"set_option maxHeartbeats {hb} in\n{openLine}theorem GaiMuaRpc.target : (\n{stmt}\n) := (\n{proof}\n)\n"
  let (env', msgs) ← Elab.process src st.env {} (fileName := "<gaimua-rpc>")
  let errs ← errorsOf msgs
  if !errs.isEmpty then
    let budget := errs.any fun e => (e.splitOn "heartbeats").length > 1 || (e.splitOn "timeout").length > 1
    if budget then
      return result st (.obj [("tag", .str "Timeout"), ("budget", .str s!"maxHeartbeats {hb}"),
        ("code", .str "F-KER-TASK-BUDGET-EXHAUSTED")]) {} nothingConcluded
    return result st (rejection "F-KRN-ELABORATION-FAILED" (String.intercalate "\n" (errs.take 5))) {}
      nothingConcluded
  let added : Std.HashMap Name ConstantInfo :=
    env'.constants.map₂.toList.foldl (fun m (n, ci) => m.insert n ci) {}
  -- the judgment: replay every added declaration through the kernel, starting from the base environment
  let kenv ← try
      pure (Except.ok (← Kernel.Environment.replay added st.env.toKernelEnv))
    catch e => pure (Except.error (toString e))
  match kenv with
  | .error e =>
    return result st (rejection "F-KRN-KERNEL-REJECTED" e) { kernelAcceptance := "Rejected" } nothingConcluded
  | .ok kenv =>
  let (some (.thmInfo thm), some (.defnInfo sdef)) := (kenv.find? `GaiMuaRpc.target, kenv.find? `GaiMuaRpc.statement)
    | return result st (rejection "F-KRN-KERNEL-REJECTED" "the target theorem is not in the replayed environment")
        { kernelAcceptance := "Rejected" } nothingConcluded
  let j : Judgments := { kernelAcceptance := "Accepted" }
  let aux := fun n => added.contains n
  -- the syntactic comparison after unfolding the request's auxiliary declarations; when it fails, the kernel's own
  -- definitional equality decides (two elaborations of one statement may hold different proofs of the same
  -- instance proposition, equal by proof irrelevance). Equal up to definitional equality, the proof proves the
  -- recorded statement (M5, D55).
  let tA := normAux kenv aux auxDepth thm.type
  let sA := normAux kenv aux auxDepth sdef.value
  if tA != sA && !(Lean.Kernel.isDefEqGuarded (Lean.Environment.ofKernelEnv kenv) {} tA sA) then
    return result st (rejection "F-PRF-TARGET-DRIFT" "the checked theorem's type differs from the recorded statement")
      j nothingConcluded
  let axs ← axiomsOf kenv `GaiMuaRpc.target
  let names := axs.map toString
  let bad := axs.filter fun a => !TrustedBase.admittedAxioms.contains a.toString
  if let a :: _ := bad then
    return result st (rejection (axiomCode a) s!"axiom closure contains {a}")
      { j with axiomClosure := "OutsideSet", axioms := names } nothingConcluded
  let stmtDigest := Hex.encode (Sha256.hash stmt.toUTF8)
  let value := Json.obj [
    ("statement_sha256", .str stmtDigest), ("statement_expr_hash", .str (hex64 (hash thm.type))),
    ("declarations_replayed", .int added.size), ("axioms", jstr names)]
  return result st (.obj [("tag", .str "Success"), ("value", value)])
    { j with axiomClosure := "Approved", axioms := names }
    (.obj [("site", .str "global"), ("world", .str worldId),
      ("scope", .str "the statement under its own hypotheses, in the pinned environment")])

/-! ## `judge` -/

/-- A judgment of `GaiMua.Core`, routed by `GaiMua.JudgeMath` and `GaiMua.Judge`. The result carries the fields every kernel result
carries; the judgment holds on the record submitted, and nothing beyond it is concluded. -/
def judge (st : State) (params : Json) : Json :=
  let out := Judge.withSubmittedIdentity params (JudgeCognition.routeAll params st.hash st.authorities)
  .obj [("outcome", out), ("judgment", .str ((params.getStr? "judgment").getD "")),
    ("judgments", .obj [("decided_by", .str "GaiMua.Core (ring R1)")]),
    ("world", .obj [("id", .str worldId), ("version", .str st.fingerprint)]),
    ("licence", .obj [("grade", .str "S0"), ("cap", .str "a judgment on a submitted record, not a proof")]),
    ("holds_on", .obj [("site", .str "record"), ("scope", .str "the record submitted with the request")])]

/-! ## `judge licence`: discharge by receipt -/

/-- Every proof payload in the receipts, with the hypothesis receipts of citations, to the citation depth. -/
def proofPayloads : Nat → List Json → List Json
  | 0, _ => []
  | fuel + 1, rs => rs.flatMap fun j =>
    let pl := (j.get? "payload").getD .null
    (if j.getStr? "kind" == some "proof" then [pl] else []) ++
      proofPayloads fuel ((pl.getArr? "hypothesis_receipts").getD [])

/-- Re-check the statement and proof of every proof receipt; the SHA-256 of those that pass. -/
def provenStatements (st : State) (rs : List Json) : IO (List String) := do
  let mut out := []
  for pl in (proofPayloads (Licence.citationDepth + 1) rs).take 16 do
    let some stmt := pl.getStr? "statement" | continue
    let hb := min ((pl.getInt? "heartbeats").getD 200000) 2000000
    let params := Json.obj [("statement", .str stmt), ("proof", (pl.get? "proof").getD (.str "")),
      ("heartbeats", .int hb), ("opens", (pl.get? "opens").getD (.arr []))]
    let r ← check st params
    if ((r.get? "outcome").bind (·.getStr? "tag")) == some "Success" then
      out := out ++ [Hex.encode (Sha256.hash stmt.toUTF8)]
  return out

def rerunTag (q : Json) : Json :=
  match (JudgeMath.route q).getStr? "tag" with
  | some t => .obj [("tag", .str t)]
  | none => .obj []

def licence (st : State) (params : Json) : IO Json := do
  let proven ← provenStatements st ((params.getArr? "receipts").getD [])
  let O : Licence.Oracles := ⟨proven, rerunTag, st.authorities.filterMap Hex.decode⟩
  let out := Judge.withSubmittedIdentity params (JudgeMath.licenceWith O params)
  return .obj [("outcome", out), ("judgment", .str "licence"),
    ("judgments", .obj [("decided_by", .str "GaiMua.Core (ring R1)"), ("proofs_rechecked", .int proven.length)]),
    ("world", .obj [("id", .str worldId), ("version", .str st.fingerprint)]),
    ("licence", .obj [("grade", .str "S0"), ("cap", .str "a judgment on the receipts submitted, not a proof of the move")]),
    ("holds_on", .obj [("site", .str "record"), ("scope", .str "the rule, target and epoch of the request")])]

/-! ## `judge proof_search` (ALG-114) and `judge proof_repair` (ALG-116) -/

def succeeded (r : Json) : Bool := ((r.get? "outcome").bind (·.getStr? "tag")) == some "Success"

def outcomeCode (r : Json) : String :=
  ((r.get? "outcome").bind fun o => (o.getStr? "code").orElse fun _ => o.getStr? "tag").getD ""

def contractResult (st : State) (judgment : String) (out : Json) : Json :=
  .obj [("outcome", out), ("judgment", .str judgment),
    ("judgments", .obj [("decided_by", .str "GaiMua.Core (ring R1); candidates elaborated and replayed by the kernel")]),
    ("world", .obj [("id", .str worldId), ("version", .str st.fingerprint)]),
    ("licence", .obj [("grade", .str "S0"), ("cap", .str "a candidate for an external adapter, not a proof receipt")]),
    ("holds_on", .obj [("site", .str "record"), ("scope", .str "the locked target of the request")])]

def strsOf (p : Json) (k : String) : List String :=
  ((p.getArr? k).getD []).filterMap fun | .str s => some s | _ => none

/-- Try each candidate proof against the statement, in order, within `budget`; the first the kernel accepts. -/
def firstAccepted (st : State) (stmt : String) (hb : Int) (opens : Json) (cands : List String) :
    IO (Option String × List String) := do
  let mut trace := []
  for c in cands do
    let r ← check st (.obj [("statement", .str stmt), ("proof", .str c), ("heartbeats", .int hb), ("opens", opens)])
    if succeeded r then return (some c, trace ++ [s!"{c}: accepted"])
    trace := trace ++ [s!"{c}: {outcomeCode r}"]
  return (none, trace)

def proofCandidate (stmt c : String) : Json :=
  .obj [("proof", .str c), ("statement_sha256", .str (Hex.encode (Sha256.hash stmt.toUTF8))),
    ("kernel_checkable", .bool true), ("receipt", .str "none: an external adapter issues the proof receipt")]

def proofSearch (st : State) (p : Json) : IO Json := do
  let wrap := contractResult st "proof_search"
  match Contracts.Classes.noSelfCertification (Judge.bool p "issue_receipt") with
  | .error (c, d) => return wrap (Judge.reject c "issue_receipt" d)
  | .ok () =>
  let stmt := (p.getStr? "statement").getD ""
  let hb := min ((p.getInt? "heartbeats").getD 200000) 2000000
  let budget := Judge.nat p "budget"
  -- the retrieval scope of the skeleton and world, when given (E10): premises outside it are excluded and reported
  let (premises, excluded) := match Method.scopeOf ((p.getStr? "skeleton").getD "") ((p.getStr? "world").getD "") with
    | some sc => Method.restrict sc (strsOf p "premises")
    | none => (strsOf p "premises", [])
  let cands := (strsOf p "tactics").map fun t =>
    if t == "simp_premises" then s!"by simp [{String.intercalate ", " premises}]" else s!"by {t}"
  let (found, trace) ← firstAccepted st stmt hb ((p.get? "opens").getD (.arr [])) (cands.take budget)
  let cs := match found with | some c => [⟨proofCandidate stmt c, 1, s!"tactic search over {cands.length} candidates"⟩] | none => []
  let trace := if excluded.isEmpty then trace else trace ++ [s!"excluded by the retrieval scope: {excluded}"]
  return wrap (JudgeContracts.envelope (Contracts.Classes.heuristic "ALG-114" budget cs trace))

def proofRepair (st : State) (p : Json) : IO Json := do
  let wrap := contractResult st "proof_repair"
  let stmt := (p.getStr? "statement").getD ""
  match Contracts.Classes.targetLocked ((p.getStr? "target_sha256").getD "") (Hex.encode (Sha256.hash stmt.toUTF8)) with
  | .error (c, d) => return wrap (Judge.reject c "statement" d)
  | .ok () =>
  let hb := min ((p.getInt? "heartbeats").getD 200000) 2000000
  let budget := Judge.nat p "budget"
  let opens := (p.get? "opens").getD (.arr [])
  let failing := (p.getStr? "failing_proof").getD ""
  let r0 ← check st (.obj [("statement", .str stmt), ("proof", .str failing), ("heartbeats", .int hb), ("opens", opens)])
  if succeeded r0 then
    return wrap (JudgeContracts.envelope (Contracts.Classes.heuristic "ALG-116" budget []
      ["the proof does not fail against the locked target; there is nothing to repair"]))
  let edits := (strsOf p "edits").map (s!"by {·}")
  let (found, trace) ← firstAccepted st stmt hb opens (edits.take budget)
  let cs := match found with | some c => [⟨proofCandidate stmt c, 1, "approved edit grammar"⟩] | none => []
  return wrap (JudgeContracts.envelope (Contracts.Classes.heuristic "ALG-116" budget cs
    (s!"original proof: {outcomeCode r0}" :: trace)))

/-! ## `method.gap`, `method.check`, `method.library` (M2.6, E1 and E8) -/

def entryJson (e : Method.Entry) : Json := .obj [
  ("world", .str e.world), ("skeleton", .str e.skeleton), ("role", .str e.role), ("stand_in", .str e.standIn),
  ("kind", .str e.kind.tag), ("certificate", .str e.certificate), ("profile", jstr e.profile),
  ("source", .str e.source)]

def gapJson (g : Method.RoleGap) : Json := .obj [
  ("skeleton", .str g.skeleton), ("world", .str g.world), ("role", .str g.role), ("interface", .str g.interface),
  ("requirement", .str g.requirement), ("kinds", jstr (g.kinds.map Method.CertKind.tag)),
  ("rising_sea_manifest", g.trigger)]

def roleJson (r : Method.Role) : Json := .obj [
  ("name", .str r.name), ("interface", .str r.interface), ("requirement", .str r.requirement),
  ("kinds", jstr (r.kinds.map Method.CertKind.tag))]

def declJson (d : Method.SkeletonDecl) : Json := .obj [
  ("id", .str d.id), ("family", .str d.family), ("roles", .arr (d.roles.map roleJson)),
  ("constraints", jstr d.constraints), ("conclusion", .str d.conclusion),
  ("sound_theorem", match d.soundTheorem with | some t => .str t | none => .null),
  ("history", .arr (d.history.map fun h => .obj [("work", .str h.work), ("field", .str h.field),
    ("source", .str h.source), ("stands", .obj (h.stands.map fun (r, s) => (r, .str s)))]))]

def worldJson (w : Method.World) : Json := .obj [
  ("id", .str w.id), ("toy", .bool w.kind.isToy), ("kind", .str (reprStr w.kind)), ("description", .str w.description)]

def bindingJson (b : Method.Binding) : Json := .obj [
  ("world", .str b.world), ("skeleton", .str b.skeleton), ("skeleton_term", .str b.skeletonTerm),
  ("instance_term", .str b.instanceTerm), ("source", .str b.source)]

def catalogueJson (e : Method.Catalogue.Item) : Json := .obj [
  ("id", .str e.id), ("capability", .str e.capability), ("description", .str e.description), ("serves", .str e.serves),
  ("status", .str e.status), ("theorem", .str e.theoremName), ("statement", .str e.statement), ("source", .str e.source),
  ("remedies", jstr e.remedies)]

def methodResult (st : State) (judgment : String) (out : Json) (decidedBy : String) : Json :=
  .obj [("outcome", out), ("judgment", .str judgment),
    ("judgments", .obj [("decided_by", .str decidedBy)]),
    ("world", .obj [("id", .str worldId), ("version", .str st.fingerprint)]),
    ("licence", .obj [("grade", .str "S0"), ("cap", .str "a method judgment on the registry of the pinned environment")]),
    ("holds_on", .obj [("site", .str "record"), ("scope", .str "the skeleton and world of the request")])]

/-- The registry of the request: the pinned registry without the entries the request names under `without`
(a world and a role each), so that a deleted entry can be shown to produce its gap. -/
def registryOf (p : Json) : List Method.Entry :=
  let drop := ((p.getArr? "without").getD []).filterMap fun j =>
    match j.getStr? "world", j.getStr? "role" with
    | some w, some r => some (w, r)
    | _, _ => none
  -- entries admitted by an earlier round (E9): each with its receipt and well formed; the kernel rechecks its
  -- certificate whenever an instance uses it, so admission adds candidates and never a conclusion
  let admitted := ((p.getArr? "admitted").getD []).filterMap fun j => do
    let e ← JudgeRounds.entryOf? ((j.get? "entry").getD .null)
    if Method.admits Method.Library.all ((j.getStr? "receipt").getD "") e then some e else none
  (Method.Entries.registry ++ admitted).filter fun e => !drop.contains (e.world, e.role)

def methodLibrary (st : State) : Json :=
  methodResult st "method.library" (.obj [("tag", .str "Success"), ("value", .obj [
    ("library", .arr (Method.Library.all.map declJson)), ("worlds", .arr (Method.Entries.worlds.map worldJson)),
    ("bindings", .arr (Method.Entries.bindings.map bindingJson)),
    ("entries", .arr (Method.Entries.registry.map entryJson)),
    ("catalogue", .arr (Method.Catalogue.all.map catalogueJson))])]) "GaiMua.Core.Method (ring R1)"

/-- The plan of a skeleton in a world, its gaps with their rising-sea manifests, and, given a toy world, the transfer
plan and the decision on starting the campaign (`[GM-MCL-005]`, `[GM-MCL-008]`, `[GM-MCL-009]`). -/
def methodGap (st : State) (p : Json) : Json :=
  let wrap := fun out => methodResult st "method.gap" out "GaiMua.Core.Method (ring R1)"
  let sk := (p.getStr? "skeleton").getD ""
  let world := (p.getStr? "world").getD ""
  match Method.declOf Method.Library.all sk with
  | none => wrap (rejection "F-MCL-SOUNDNESS-ABSENT" s!"{sk} is not a skeleton of the library")
  | some d =>
    let reg := registryOf p
    let plan := (Method.plan reg d world).map fun (r, x) => match x with
      | .ok e => Json.obj [("role", .str r), ("entry", entryJson e)]
      | .error g => Json.obj [("role", .str r), ("gap", gapJson g)]
    let base : List (String × Json) := [("skeleton", .str d.id), ("world", .str world), ("plan", .arr plan),
      ("gaps", .arr ((Method.gaps reg d world).map gapJson)), ("complete", .bool (Method.complete reg d world)),
      ("proved", .bool d.soundTheorem.isSome)]
    let toyPart : List (String × Json) := match p.getStr? "toy_world" with
      | none => []
      | some toy =>
        let c : Method.CampaignStart := ⟨d.id, toy, world, (p.getStr? "toy_receipt").getD ""⟩
        [("transfer", .arr ((Method.transferPlan reg d toy world).map fun (r, m) =>
            .obj [("role", .str r), ("migration", .str m.tag)])),
         ("may_start", match Method.mayStart Method.Library.all Method.Entries.worlds reg c with
            | .ok () => .obj [("decision", .str "start")]
            | .error (code, why) => .obj [("decision", .str "refuse"), ("code", .str code), ("detail", .str why)])]
    wrap (.obj [("tag", .str "Success"), ("value", .obj (base ++ toyPart))])

/-- Assemble an instance of a skeleton in a world from the registry and have the kernel check it (`[GM-MCL-002]`,
`[GM-MCL-006]`). The search (ring R2) proposes combinations of registered certificates within the budget; each is a
statement and a proof term that `check` elaborates and replays; the first accepted is returned with the entries it
used. A stated family, a role gap or a literature certificate (E10) is refused before any search. -/
def methodCheck (st : State) (p : Json) : IO Json := do
  let wrap := fun out => methodResult st "method.check" out "the Lean kernel (replay), on candidates of ring R2"
  let sk := (p.getStr? "skeleton").getD ""
  let world := (p.getStr? "world").getD ""
  let budget := (Judge.nat p "budget")
  let hb := min ((p.getInt? "heartbeats").getD 400000) 2000000
  let some d := Method.declOf Method.Library.all sk
    | return wrap (rejection "F-MCL-SOUNDNESS-ABSENT" s!"{sk} is not a skeleton of the library")
  if d.soundTheorem.isNone then
    return wrap (rejection "F-MCL-SOUNDNESS-ABSENT" s!"{sk} is stated; its soundness metatheorem is not proved")
  let reg := registryOf p
  let gs := Method.gaps reg d world
  if !gs.isEmpty then
    return wrap (.obj [("tag", .str "Rejection"), ("code", .str "F-MCL-ROLE-UNFILLED"),
      ("detail", .str s!"{gs.length} role(s) of {sk} have no stand-in in {world}"), ("gaps", .arr (gs.map gapJson))])
  let some b := Method.Entries.bindings.find? fun b => b.world == world && b.skeleton == sk
    | return wrap (rejection "F-MCL-ROLE-UNFILLED" s!"no instance of {sk} is bound in {world}")
  let some lemma := Method.Substitute.certifiedLemma d.roles.length
    | return wrap (rejection "F-MCL-CERTIFICATE-REFUSED" s!"{d.roles.length} roles: no certification lemma")
  let combos : List (List String) := match p.getArr? "certificates" with
    | some cs => [cs.filterMap fun (x : Json) => match x with | .str c => some c | _ => none]
    | none => (Method.Substitute.assemblies reg d world budget).map (·.map (·.certificate))
  let used : List (List Method.Entry) := match p.getArr? "certificates" with
    | some _ => []
    | none => Method.Substitute.assemblies reg d world budget
  if combos.any fun c => c.length != d.roles.length then
    return wrap (rejection "F-MCL-ROLE-UNFILLED" s!"one certificate per role is required ({d.roles.length})")
  if (used.flatten.any fun e => e.kind == .literature) then
    return wrap (rejection "F-MCL-CERTIFICATE-REFUSED"
      "a literature certificate enters only through the literature interface (E10), as a hypothesis")
  let stmt := Method.Substitute.statementOf b
  let mut trace : List Json := []
  for (cs, k) in combos.zip (List.range combos.length) do
    let r ← check st (.obj [("statement", .str stmt), ("proof", .str (Method.Substitute.proofOf b lemma cs)),
      ("heartbeats", .int hb)])
    if succeeded r then
      let axs := ((r.get? "judgments").bind fun j => (j.get? "axiom_closure").bind (·.get? "axioms")).getD (.arr [])
      return wrap (.obj [("tag", .str "Success"), ("value", .obj [
        ("skeleton", .str sk), ("world", .str world), ("statement", .str stmt),
        ("statement_sha256", .str (Hex.encode (Sha256.hash stmt.toUTF8))),
        ("entries", .arr ((used.getD k []).map entryJson)), ("certificates", jstr cs), ("axioms", axs),
        ("status", .str "E"), ("combinations_tried", .int (k + 1))])])
    trace := trace ++ [Json.obj [("combination", .int k), ("code", .str (outcomeCode r))]]
  return wrap (.obj [("tag", .str "Rejection"), ("code", .str "F-MCL-CERTIFICATE-REFUSED"),
    ("detail", .str s!"the kernel refused every one of {combos.length} assembled instance(s) of {sk} in {world}"),
    ("trace", .arr trace)])

/-! ## `method.closure`: the dependency closure of a conclusion (E10) -/

/-- The literature hypotheses of a statement: every `GaiMua.Method.Lit key _` among the binders of its leading
`∀`s and arrows, with its key. -/
partial def litHypotheses : Expr → List String
  | .forallE _ ty body _ =>
    let here := match ty.getAppFn, ty.getAppArgs with
      | .const `GaiMua.Method.Lit _, #[.lit (.strVal k), _] => [k]
      | _, _ => []
    here ++ litHypotheses body
  | _ => []

/-- The statement as the elaborator produces it for `check` (a definition of type `Prop`, in the pinned
environment); `check` has already judged the pair, so this only reads the hypotheses. -/
def statementExpr (st : State) (stmt : String) : IO (Option Expr) := do
  let src := s!"def GaiMuaRpc.statement : Prop := (
{stmt}
)
"
  let (env', msgs) ← Elab.process src st.env {} (fileName := "<gaimua-rpc>")
  if !(← errorsOf msgs).isEmpty then return none
  match env'.find? `GaiMuaRpc.statement with
  | some (.defnInfo d) => return some d.value
  | _ => return none

/-- Check a statement and its proof, and report what is proved and what is assumed: the admitted axioms of the
kernel's replay, and each literature input among the hypotheses with its source and status. An unregistered input
is refused. The status of the conclusion is `E` only with no literature hypothesis, and at most `C` when an
assumed input is an external claim (`Q`). -/
def methodClosure (st : State) (p : Json) : IO Json := do
  let r ← check st p
  let wrap := fun out => methodResult st "method.closure" out "the Lean kernel (replay) and GaiMua.Core.Method (ring R1)"
  if !succeeded r then return wrap ((r.get? "outcome").getD .null)
  let stmt := (p.getStr? "statement").getD ""
  let keys := match (← statementExpr st stmt) with
    | some ty => litHypotheses ty
    | none => []
  match keys.find? (fun k => (Method.literatureOf k).isNone) with
  | some k => return wrap (rejection "F-MCL-LITERATURE-UNREGISTERED" s!"{k} is not a registered literature input")
  | none =>
  let axs := ((r.get? "judgments").bind fun j => (j.get? "axiom_closure").bind (·.get? "axioms")).getD (.arr [])
  let assumed := keys.filterMap Method.literatureOf
  return wrap (.obj [("tag", .str "Success"), ("value", .obj [
    ("statement_sha256", .str (Hex.encode (Sha256.hash stmt.toUTF8))),
    ("proved", .obj [("kernel_replay", .str "Accepted"), ("axioms", axs)]),
    ("assumed", .arr (assumed.map fun l => .obj [("key", .str l.key), ("statement", .str l.statement),
      ("source", .str l.source), ("status", .str l.status)])),
    ("status", .str (Method.conclusionStatus keys))])])

/-! ## The JSON-RPC loop -/

/-! ## `tactic.step` (ring R2, M3.5)

One tactic on a proof state, for a step-level proposer (`GaiMua.Attack.step`). The answer is the remaining goals, or
that none remains, or Lean's error; it is not a judgment, and a step that leaves no goal is a candidate the client
must still send to `check`. -/

def tacticStep (st : State) (p : Json) : IO Json := do
  let notJudged : Json := .obj [("site", .str "none"),
    ("note", .str "tactic.step is ring R2: it reports goals and concludes nothing; a proof is judged by check")]
  let some stmt := p.getStr? "statement"
    | return result st (rejection "F-KFC-UNPARSED-DECLARED" "params.statement is required") {} notJudged
  let some hb := p.getInt? "heartbeats"
    | return result st (rejection "F-AXM-BUDGET-ABSENT" "a step runs only under a declared heartbeat budget") {}
        notJudged
  if hb ≤ 0 || hb > maxHeartbeatsCeiling then
    return result st (rejection "F-AXM-BUDGET-ABSENT" s!"heartbeats must lie in [1, {maxHeartbeatsCeiling}]") {}
      notJudged
  let strs := fun (k : String) => ((p.getArr? k).getD []).filterMap fun | .str s => some s | _ => none
  let opens := strs "opens"
  if opens.any (!isIdent ·) then
    return result st (rejection "F-KFC-UNPARSED-DECLARED" "params.opens holds namespace names only") {} notJudged
  let tactics := strs "tactics"
  if tactics.isEmpty then
    return result st (rejection "F-KFC-UNPARSED-DECLARED" "params.tactics holds at least one tactic") {} notJudged
  -- the six-state outcome of every result (Success, Timeout, Rejection); the step's own tag is in the value
  match ← GaiMua.Attack.step st.env stmt opens tactics hb with
  | .timeout =>
    return result st (.obj [("tag", .str "Timeout"), ("budget", .str s!"maxHeartbeats {hb}"),
      ("code", .str "F-KER-TASK-BUDGET-EXHAUSTED")]) {} notJudged
  | .malformed d => return result st (rejection "F-KFC-UNPARSED-DECLARED" d) {} notJudged
  | o =>
    let extra : List (String × Json) := match o with
      | .goals gs => [("goals", jstr gs)]
      | .failed es => [("errors", jstr es)]
      | .noGoals tips => if tips.isEmpty then [] else [("suggestions", jstr tips)]
      | _ => []
    return result st (.obj [("tag", .str "Success"), ("value", .obj ([("step", .str o.tag)] ++ extra))]) {}
      notJudged

/-! ## `index.resolve`, `index.premises` (ring R2, M3.5-3)

Suggestions over the loaded library (`GaiMua.Attack.Index`): current names for names the library does not have, and
the theorems most relevant to a statement. They conclude nothing. -/

def indexNote : Json := .obj [("site", .str "none"),
  ("note", .str "index methods are ring R2: they suggest names and premises and conclude nothing")]

def indexResolve (st : State) (p : Json) : IO Json := do
  let names := ((p.getArr? "names").getD []).filterMap fun | .str s => some s | _ => none
  -- a written name may carry primes and subscripts (`mul_le_mul_left'`, `div_le_iff₀`); no separators or quotes
  let nameOk := fun (s : String) => !s.isEmpty && s.length ≤ 200 &&
    s.all fun (c : Char) => !c.isWhitespace && !"()[]{}⟨⟩,:;`\"«»".contains c
  if names.isEmpty || names.length > 64 || names.any (!nameOk ·) then
    return result st (rejection "F-KFC-UNPARSED-DECLARED" "params.names holds 1 to 64 identifiers") {} indexNote
  let ix ← GaiMua.Attack.libraryIndex st.env
  let rows := names.map fun s =>
    let n := s.toName
    let cands := if st.env.contains n then [n] else GaiMua.Attack.resolveName st.env ix n
    (s, jstr (cands.map toString))
  return result st (.obj [("tag", .str "Success"), ("value", .obj [("candidates", .obj rows)])]) {} indexNote

def indexPremises (st : State) (p : Json) : IO Json := do
  let some stmt := p.getStr? "statement"
    | return result st (rejection "F-KFC-UNPARSED-DECLARED" "params.statement is required") {} indexNote
  let opens := ((p.getArr? "opens").getD []).filterMap fun | .str s => some s | _ => none
  if opens.any (!isIdent ·) then
    return result st (rejection "F-KFC-UNPARSED-DECLARED" "params.opens holds namespace names only") {} indexNote
  let k := ((p.getInt? "k").getD 16).toNat
  if k == 0 || k > 64 then
    return result st (rejection "F-KFC-UNPARSED-DECLARED" "params.k lies in [1, 64]") {} indexNote
  match ← GaiMua.Attack.statementConstants st.env stmt opens with
  | .error e => return result st (rejection "F-KFC-UNPARSED-DECLARED" e) {} indexNote
  | .ok q =>
    let ix ← GaiMua.Attack.libraryIndex st.env
    let top := GaiMua.Attack.rankPremises ix q k
    let mut rows : List Json := []
    for (n, _) in top do
      rows := rows ++ [.obj [("name", .str (toString n)), ("signature", .str (← GaiMua.Attack.signature st.env n))]]
    return result st (.obj [("tag", .str "Success"), ("value", .obj [("premises", .arr rows),
      ("query_constants", jstr (q.toList.map toString))])]) {} indexNote

/-! ## `world.admit` (M4-1): a Lean-carried world

The declarations are screened (one declaration command each; definition, theorem, structure, inductive, instance or
abbreviation; no `unsafe`, `partial`, `implemented_by` or `extern`), elaborated together in the namespace
`GaiMuaWorld` with the non-emptiness witnesses, and every added constant is replayed through the kernel. The axiom
closure of every declaration is computed on the replayed environment; an added `axiom`, of any name, is reported as
a declaration outside the trusted base. The obligations are then elaborated one by one on the world and replayed.
What was found is an admission report, decided by `GaiMua.Discover.admissible` (ring R1, `admit_sound`). -/

partial def tokensOf : Syntax → List String
  | .atom _ v => [v]
  | .ident _ _ n _ => [n.toString]
  | .node _ _ args => args.toList.flatMap tokensOf
  | .missing => []

def worldKinds : List (Name × String) :=
  [(``Lean.Parser.Command.definition, "definition"), (``Lean.Parser.Command.«theorem», "theorem"),
   (``Lean.Parser.Command.«structure», "structure"), (``Lean.Parser.Command.«inductive», "inductive"),
   (``Lean.Parser.Command.«instance», "instance"), (``Lean.Parser.Command.«abbrev», "abbrev")]

/-- The kind of one declaration command, or why it is not admitted. -/
def screenDecl (env : Environment) (src : String) : Except String String := do
  let stx ← Parser.runParserCategory env `command src
  unless stx.getKind == ``Lean.Parser.Command.declaration do
    throw "not a declaration command"
  let some (_, kind) := worldKinds.find? (·.1 == stx[1].getKind)
    | throw s!"the declaration kind {stx[1].getKind} is not admitted in a world"
  let mods := tokensOf stx[0]
  if mods.any fun m => m == "unsafe" || m == "partial" || m == "implemented_by" || m == "extern" then
    throw "unsafe, partial, implemented_by and extern are not admitted in a world"
  return kind

def strField (j : Json) (k : String) : String := (j.getStr? k).getD ""

def worldAdmit (st : State) (p : Json) : IO Json := do
  let note : Json := .obj [("site", .str "the world's declarations"),
    ("note", .str "an admitted world is a definitional extension of Lean with the three admitted axioms")]
  let refuse := fun (code detail : String) => result st (rejection code detail) {} note
  let decls := ((p.getArr? "declarations").getD [])
  let witnesses := ((p.getArr? "witnesses").getD [])
  let obligations := ((p.getArr? "obligations").getD [])
  let reopens := ((p.getArr? "reopens").getD []).filterMap fun | .str s => some s | _ => none
  let opens := ((p.getArr? "opens").getD []).filterMap fun | .str s => some s | _ => none
  if opens.any (!isIdent ·) then return refuse "F-KFC-UNPARSED-DECLARED" "params.opens holds namespace names only"
  if decls.isEmpty || decls.length > 200 then
    return refuse "F-TGD-WORLD-EMPTY-DECLARATIONS" "a world carries 1 to 200 declarations"
  let penv ← GaiMua.Attack.scopedEnv st.env opens
  -- screen every declaration given by source; a reference names a constant the environment has
  let mut sources : List String := []
  let mut evid : List (String × String × Bool) := []   -- (full name, kind, is a reference)
  for d in decls do
    let name := strField d "name"
    let kind := strField d "kind"
    if !isIdent name then return refuse "F-KFC-UNPARSED-DECLARED" s!"declaration name {name} is not an identifier"
    if kind == "reference" then
      evid := evid ++ [(name, kind, true)]
    else
      let src := strField d "source"
      match screenDecl penv src with
      | .error e => return refuse "F-TGD-WORLD-DECLARATION" s!"{name}: {e}"
      | .ok k =>
        if k != kind then return refuse "F-TGD-WORLD-DECLARATION" s!"{name}: declared {kind}, written {k}"
        sources := sources ++ [src]
        evid := evid ++ [("GaiMuaWorld." ++ name, kind, false)]
  let mut wsrc : List String := []
  let mut i := 0
  for w in witnesses do
    let carrier := strField w "carrier"
    let term := strField w "term"
    for (what, s) in [("carrier", carrier), ("term", term)] do
      if let .error e := Parser.runParserCategory penv `term s then
        return refuse "F-KFC-UNPARSED-DECLARED" s!"witness {i}: the {what} is not one Lean term: {e}"
    -- a carrier `_` asks the kernel to take the carrier from the term
    wsrc := wsrc ++ [if carrier.trimAscii.toString == "_" then s!"noncomputable def witness_{i} := ({term})"
      else s!"noncomputable def witness_{i} : ({carrier}) := ({term})"]
    i := i + 1
  let openLine := if opens.isEmpty then "" else "open " ++ String.intercalate " " opens ++ "\n"
  let src := openLine ++ "namespace GaiMuaWorld\n" ++ String.intercalate "\n\n" (sources ++ wsrc) ++
    "\nend GaiMuaWorld\n"
  let (env', msgs) ← Elab.process src st.env {} (fileName := "<gaimua-world>")
  let errs ← errorsOf msgs
  let added : Std.HashMap Name ConstantInfo :=
    env'.constants.map₂.toList.foldl (fun m (n, ci) => m.insert n ci) {}
  let kenv ← try pure (some (← Kernel.Environment.replay added st.env.toKernelEnv)) catch _ => pure none
  let found := fun (n : Name) => match kenv with
    | some k => (k.find? n).isSome
    | none => false
  let mut declEv : List GaiMua.Discover.DeclEvidence := []
  for (full, kind, isRef) in evid do
    let n := full.toName
    let present := if isRef then st.env.contains n else errs.isEmpty && found n
    let axs ← if present then
        (match kenv with
          | some k => axiomsOf k n
          | none => axiomsOf st.env.toKernelEnv n)
      else pure []
    declEv := declEv ++ [⟨full, (GaiMua.Discover.DeclKind.ofString kind).getD .definition, present,
      axs.map toString, false⟩]
  -- an added axiom of any name is a declaration outside the trusted base
  for (n, ci) in added.toList do
    if let .axiomInfo _ := ci then
      declEv := declEv ++ [⟨n.toString, .definition, true, [n.toString], false⟩]
  let witEv : List GaiMua.Discover.WitnessEvidence := (List.range witnesses.length).map fun k =>
    ⟨s!"witness_{k}", errs.isEmpty && found (s!"GaiMuaWorld.witness_{k}").toName⟩
  -- obligations, one by one, on the elaborated world
  let mut oblEv : List GaiMua.Discover.ObligationEvidence := []
  let mut oblJ : List Json := []
  for o in obligations do
    let oname := strField o "name"
    let stmt := strField o "statement"
    let proof := strField o "proof"
    -- the result and, when it is not proved, why (a diagnostic, not an obstruction)
    let (ok, why, oaxs) ← if !errs.isEmpty || kenv.isNone || !isIdent oname then
        pure (false, ["the world did not elaborate, or the obligation name is not an identifier"], []) else
      match Parser.runParserCategory penv `term stmt, Parser.runParserCategory penv `term proof with
      | .ok _, .ok _ =>
        let osrc := openLine ++ s!"theorem GaiMuaWorld.obligation_{oname} : (\n{stmt}\n) := (\n{proof}\n)\n"
        let osrc := "open GaiMuaWorld in\n" ++ osrc
        let (envO, msgsO) ← Elab.process osrc env' {} (fileName := "<gaimua-obligation>")
        let errsO ← errorsOf msgsO
        if !errsO.isEmpty then pure (false, errsO.take 3, []) else
        let addedO : Std.HashMap Name ConstantInfo :=
          envO.constants.map₂.toList.foldl (fun m (n, ci) => if added.contains n then m else m.insert n ci) {}
        match kenv with
        | none => pure (false, ["the world was not replayed"], [])
        | some k =>
          match (← (try pure (some (← Kernel.Environment.replay addedO k)) catch _ => pure none)) with
          | none => pure (false, ["the kernel refused the obligation's proof"], [])
          | some k2 =>
            let axs ← axiomsOf k2 s!"GaiMuaWorld.obligation_{oname}".toName
            let within := axs.all fun a => TrustedBase.admittedAxioms.contains a.toString
            pure (within, if within then [] else axs.map toString, axs.map toString)
      | _, _ => pure (false, ["the statement or the proof is not one Lean term"], [])
    let status := if ok then "proved" else "open"
    oblEv := oblEv ++ [⟨oname, status⟩]
    oblJ := oblJ ++ [.obj [("name", .str oname), ("status", .str status), ("diagnostic", jstr why),
      ("statement_sha256", .str (Hex.encode (Sha256.hash stmt.toUTF8))), ("axioms", jstr oaxs)]]
  let digestBody : Json := .obj [("predecessor", (p.get? "predecessor").getD .null),
    ("declarations", .arr decls), ("witnesses", .arr witnesses), ("opens", jstr opens)]
  let wid := match Frame.jcsDigest "GAI-MUA/JCS/ARTIFACT-PAYLOAD/v1" "gaimua.world/v1" digestBody with
    | .ok d => d.hex
    | .error e => "unavailable: " ++ e.code
  let report : GaiMua.Discover.AdmissionReport :=
    ⟨wid, p.getStr? "predecessor", p.getStr? "expected_predecessor", declEv, witEv, oblEv, reopens⟩
  let evidence : Json := .obj [("world", .str wid),
    ("declarations", .arr (declEv.map fun d => .obj [("name", .str d.name), ("replayed", .bool d.replayed),
      ("axioms", jstr d.axioms)])),
    ("witnesses", .arr (witEv.map fun w => .obj [("carrier", .str w.carrier), ("checked", .bool w.checked)])),
    ("obligations", .arr oblJ), ("elaboration_errors", jstr (errs.take 5))]
  match GaiMua.Discover.decideAdmission report with
  | .ok () => return result st (.obj [("tag", .str "Success"), ("value", evidence)]) {} note
  | .error (code, detail) =>
    return result st (.obj [("tag", .str "Rejection"), ("code", .str code), ("detail", .str detail),
      ("evidence", evidence)]) {} note

def rpcError (id : Json) (code : Int) (msg : String) (data : Json := .null) : Json :=
  .obj [("jsonrpc", .str "2.0"), ("id", id), ("error", .obj [("code", .int code), ("message", .str msg),
    ("data", data)])]

def handle (st : State) (line : String) : IO Json := do
  let req ← match Json.parse line with
    | .ok j => pure j
    | .error e => return rpcError .null (-32700) s!"parse error: {e.code} {e.detail}"
  let id := (req.get? "id").getD .null
  if Json.canonical req != line then
    return rpcError id (-32600) "the request is not RFC 8785 canonical JSON"
  if req.getStr? "jsonrpc" != some "2.0" then return rpcError id (-32600) "jsonrpc must be \"2.0\""
  let some method := req.getStr? "method" | return rpcError id (-32600) "method must be a string"
  let params := (req.get? "params").getD (.obj [])
  let reqDigest := match Frame.jcsDigest "GAI-MUA/JCS/KERNEL-RPC/v1" "gaimua.kernel.request/v1" req with
    | .ok d => d.hex
    | .error e => e.code
  let body ← if method == "info" then
      pure (some (.obj [("info", st.info)]))
    else if method == "check" then
      pure (some (← check st params))
    else if method == "judge" then
      if params.getStr? "judgment" == some "licence" then pure (some (← licence st params))
      else if params.getStr? "judgment" == some "proof_search" then pure (some (← proofSearch st params))
      else if params.getStr? "judgment" == some "proof_repair" then pure (some (← proofRepair st params))
      else pure (some (judge st params))
    else if method == "method.library" then pure (some (methodLibrary st))
    else if method == "method.gap" then pure (some (methodGap st params))
    else if method == "method.check" then pure (some (← methodCheck st params))
    else if method == "method.closure" then pure (some (← methodClosure st params))
    else if method == "tactic.step" then pure (some (← tacticStep st params))
    else if method == "index.resolve" then pure (some (← indexResolve st params))
    else if method == "index.premises" then pure (some (← indexPremises st params))
    else if method == "world.admit" then pure (some (← worldAdmit st params))
    else pure none
  match body with
  | some (.obj kvs) =>
    return .obj [("jsonrpc", .str "2.0"), ("id", id), ("result", .obj (kvs ++
      [("kernel_consistency_hash", .str st.hash), ("request_digest", .str reqDigest)]))]
  | some other => return rpcError id (-32603) "internal error" other
  | none =>
    match planned.lookup method with
    | some ms =>
      return rpcError id (-32601) s!"method {method} is not implemented in 1.0.0-dev"
        (.obj [("planned_milestone", .str ms)])
    | none => return rpcError id (-32601) s!"unknown method {method}"

def stripEol (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile (fun c => c == '\n' || c == '\r')).reverse

partial def loop (st : State) (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := stripEol line
  let resp ← try handle st line catch e =>
    pure (rpcError .null (-32603) s!"internal error: {e}")
  stdout.putStr (Json.canonical resp ++ "\n")
  stdout.flush
  loop st stdin stdout

end GaiMua.Kernel
