import Lean
import GaiMua.Req
import GaiMua.Core.Formal.TrustedBase
import GaiMua.Core.Bytes.Sha256

/-!
# The axiom audit gate (`[GM-FML-072]`; BUILD-SOFTWARE §7)

`lake exe gaimua-audit [--root M]... [--trusted P]... [--json FILE]` imports the root modules, and for every
declaration whose module lies below a trusted prefix it checks:

* `AXIOM-FORBIDDEN` — the axiom closure contains `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat` or
  `Lean.trustCompiler`;
* `AXIOM-NOT-ADMITTED` — the axiom closure contains an axiom outside {`propext`, `Classical.choice`,
  `Quot.sound`} (this includes every axiom a module declares itself, and the auxiliary axioms of `native_decide`);
* `UNSAFE` — the declaration is `unsafe`;
* `IMPLEMENTED-BY` — compiled code replaces the declaration (`@[implemented_by]`);
* `PARTIAL` — the declaration is a `partial def` (or its `_unsafe_rec` implementation): it has no equations the
  kernel can reduce, so no judgment may rest on it;
* `USES-PARTIAL` — the value uses an opaque constant implemented by compiled code (a `partial def`, or the
  `while` and `repeat` loops of `Lean.Loop`), so the kernel cannot reduce it;
* `EXTERN` — the declaration is implemented outside Lean (`@[extern]`).

Declarations of untrusted modules (`GaiMua.Engine`) are listed with their closure but not judged, except that a
theorem anywhere in `GaiMua` must satisfy the axiom rules: a theorem is a theorem wherever it lives.

The report is one JSON object: the toolchain, the roots, every theorem with its module, axioms and requirement
bindings (`@[gaimua_req]`), and the findings. The exit code is 0 exactly when there are no findings. The gate's own
negative controls are in `AuditFixtures/`, audited with `--root AuditFixtures --trusted AuditFixtures`; the gate is
trusted only while every fixture is flagged with its expected code and the clean fixture is not flagged.
-/

open Lean

namespace GaiMua.AxiomAudit

structure Finding where
  decl : Name
  module : Name
  code : String
  detail : String

/-- The axiom closures of all constants, computed once with memoisation over the dependency graph. -/
partial def axiomsOf (env : Environment) (memo : IO.Ref (Std.HashMap Name (Array Name))) (n : Name) :
    IO (Array Name) := do
  if let some a := (← memo.get)[n]? then return a
  -- mark before descending, so that a cycle through a mutual block terminates
  memo.modify (·.insert n #[])
  let some ci := env.find? n | return #[]
  let res ← match ci with
    | .axiomInfo _ => pure #[n]
    | _ => do
      let mut acc : Std.HashSet Name := {}
      let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[])
      -- inductives: constructors and recursors carry their own types
      let deps := match ci with
        | .inductInfo v => deps ++ v.ctors.toArray
        | _ => deps
      for d in deps do
        if d != n then
          for a in (← axiomsOf env memo d) do acc := acc.insert a
      pure (acc.toArray.qsort Name.lt)
  memo.modify (·.insert n res)
  return res

/-- Compiler-generated declarations that Lean itself emits for every inductive type: `T.ctorIdx` is implemented by
the `unsafe` `T.ctorIdx._impl`; every recursive definition receives an `f._unsafe_rec` for code generation. They
are produced by the toolchain, not written in the module, and are exempt from
the `UNSAFE` and `IMPLEMENTED-BY` rules by exact name pattern only. -/
def toolchainGenerated (n : Name) (impl? : Option Name) : Bool :=
  match n with
  | .str (.str _ "ctorIdx") "_impl" => true
  | .str _ "ctorIdx" => impl? == some (n.str "_impl")
  | .str _ "_unsafe_rec" => true
  | _ => false

/-- An opaque constant whose code is compiled: a `partial def`, or an opaque with `@[implemented_by]`. -/
def isCompiledOpaque (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.opaqueInfo _) => env.contains (n.str "_unsafe_rec") || (Compiler.getImplementedBy? env n).isSome
  | _ => false

/-- The compiled opaque constants reachable from a constant through types and values, memoised. -/
partial def partialsOf (env : Environment) (memo : IO.Ref (Std.HashMap Name (Array Name))) (n : Name) :
    IO (Array Name) := do
  if let some a := (← memo.get)[n]? then return a
  memo.modify (·.insert n #[])
  let some ci := env.find? n | return #[]
  let mut acc : Std.HashSet Name := {}
  if isCompiledOpaque env n then acc := acc.insert n
  else
    let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[])
    for d in deps do
      if d != n then
        for a in (← partialsOf env memo d) do acc := acc.insert a
  let res := acc.toArray.qsort Name.lt
  memo.modify (·.insert n res)
  return res

def underPrefix (pfx : List String) (m : Name) : Bool :=
  pfx.any fun p => let s := m.toString; s == p || s.startsWith (p ++ ".")

def jsonStrArr (xs : Array String) : Json := Json.arr (xs.map Json.str)

structure Args where
  roots : Array Name := #[]
  trusted : List String := []
  json : Option String := none

partial def parseArgs : List String → Args → Except String Args
  | [], a => .ok a
  | "--root" :: m :: rest, a => parseArgs rest { a with roots := a.roots.push m.toName }
  | "--trusted" :: p :: rest, a => parseArgs rest { a with trusted := a.trusted ++ [p] }
  | "--json" :: f :: rest, a => parseArgs rest { a with json := some f }
  | x :: _, _ => .error s!"unknown argument {x}"

end GaiMua.AxiomAudit

open GaiMua.AxiomAudit in
unsafe def main (argv : List String) : IO UInt32 := do
  let args ← match parseArgs argv {} with
    | .ok a => pure a
    | .error e => IO.eprintln e; return 2
  let roots := if args.roots.isEmpty then #[`GaiMua] else args.roots
  let trusted := if args.trusted.isEmpty then GaiMua.TrustedBase.trustedPrefixes else args.trusted
  let rootPrefixes := roots.toList.map (·.toString)
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (roots.map fun m => { module := m }) {} (loadExts := true)
  let memo ← IO.mkRef ({} : Std.HashMap Name (Array Name))
  let pmemo ← IO.mkRef ({} : Std.HashMap Name (Array Name))
  let admitted := GaiMua.TrustedBase.admittedAxioms
  let forbidden := GaiMua.TrustedBase.forbiddenConstants
  let mut findings : Array Finding := #[]
  let mut theorems : Array Json := #[]
  let mut audited : Nat := 0
  let names := (env.constants.map₁.toList.map (·.1)).toArray.qsort Name.lt
  for n in names do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless underPrefix rootPrefixes mod do continue
    let some ci := env.find? n | continue
    let isTrusted := underPrefix trusted mod
    let isThm := match ci with | .thmInfo _ => true | _ => false
    let axs ← axiomsOf env memo n
    audited := audited + 1
    if isTrusted || isThm then
      for a in axs do
        let s := a.toString
        if forbidden.contains s then
          findings := findings.push ⟨n, mod, "AXIOM-FORBIDDEN", s⟩
        else if !admitted.contains s then
          findings := findings.push ⟨n, mod, "AXIOM-NOT-ADMITTED", s⟩
    let impl? := Compiler.getImplementedBy? env n
    if isThm then
      -- second, independent closure: Lean's own `collectAxioms`, which the gate's must contain
      try
        let (lean, _) ← (Lean.collectAxioms n : CoreM (Array Name)).toIO
          { fileName := "<audit>", fileMap := default } { env }
        -- the gate's closure may over-approximate Lean's (it follows every constant of types and values); it
        -- must never miss an axiom Lean finds
        if lean.any (fun x => !axs.contains x) then
          findings := findings.push ⟨n, mod, "AUDIT-DISAGREES", s!"gate {axs} misses part of collectAxioms {lean}"⟩
      catch e =>
        findings := findings.push ⟨n, mod, "AUDIT-DISAGREES", s!"collectAxioms failed: {e}"⟩
    if isTrusted && !toolchainGenerated n impl? then
      if ci.isUnsafe then
        findings := findings.push ⟨n, mod, "UNSAFE", "unsafe declaration"⟩
      if let some impl := impl? then
        findings := findings.push ⟨n, mod, "IMPLEMENTED-BY", impl.toString⟩
      -- a `partial def` elaborates to an opaque constant whose code is its `_unsafe_rec`; a structurally recursive
      -- definition also receives an `_unsafe_rec` for code generation, but stays a definition with equations
      let isOpaque := match ci with | .opaqueInfo _ => true | _ => false
      if isOpaque && env.contains (n.str "_unsafe_rec") then
        findings := findings.push ⟨n, mod, "PARTIAL", "partial definition (compiled through an unsafe recursor)"⟩
      -- use of a partial function anywhere in the closure (for example the `while` loop of `Lean.Loop`): the
      -- definition becomes opaque to the kernel, so no judgment may rest on it
      let ps ← partialsOf env pmemo n
      unless ps.isEmpty do
        findings := findings.push ⟨n, mod, "USES-PARTIAL", toString (ps.toList.take 3)⟩
      if isExtern env n then
        findings := findings.push ⟨n, mod, "EXTERN", "extern declaration"⟩
    let reqs := GaiMua.requirementsOf env n
    if isThm || !reqs.isEmpty then
      let doc ← if reqs.isEmpty then pure none else Lean.findSimpleDocString? env n
      theorems := theorems.push <| Json.mkObj [
        ("name", n.toString), ("module", mod.toString),
        ("kind", if isThm then "theorem" else "definition"),
        ("trusted", isTrusted),
        ("axioms", jsonStrArr (axs.map (·.toString))),
        ("requirements", jsonStrArr reqs),
        ("doc", match doc with | some d => Json.str d | none => Json.null),
        -- the statement as the kernel holds it, for the statement-freeze gate (E10)
        ("statement_sha256", if reqs.isEmpty then Json.null
          else Json.str (GaiMua.Hex.encode (GaiMua.Sha256.hash (toString ci.type).toUTF8)))]
  let fj := findings.map fun f => Json.mkObj [
    ("decl", f.decl.toString), ("module", f.module.toString), ("code", f.code), ("detail", f.detail)]
  let report := Json.mkObj [
    ("toolchain", Lean.versionString), ("githash", Lean.githash),
    ("roots", jsonStrArr (roots.map (·.toString))), ("trusted", jsonStrArr trusted.toArray),
    ("admitted_axioms", jsonStrArr admitted.toArray), ("declarations_audited", toJson audited),
    ("theorems", Json.arr theorems), ("findings", Json.arr fj)]
  match args.json with
  | some f => IO.FS.writeFile f (report.compress ++ "\n")
  | none => pure ()
  IO.println s!"axiom audit: {audited} declarations under {rootPrefixes}, {theorems.size} theorems, {findings.size} findings"
  for f in findings do
    IO.println s!"  {f.code}  {f.decl}  ({f.module})  {f.detail}"
  return if findings.isEmpty then 0 else 1
