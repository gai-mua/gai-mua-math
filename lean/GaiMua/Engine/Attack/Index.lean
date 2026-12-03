import Lean
import Lean.Data.EditDistance
import GaiMua.Engine.Attack.Step

/-!
# Name resolution and premise retrieval over the loaded library (ring R2; M3.5-3)

Two services of the local attack engine, shared by every proposer — the local model, the symbolic portfolio and an
outside model (D43 item 4):

* **resolve** — a proposer trained on an older library writes names this library has renamed or removed; the
  probe of M3.5-1 found an unknown identifier in a third of the failed steps. For an unknown name `resolve` returns
  current candidates: the replacement a `@[deprecated]` attribute names; the same last component in another
  namespace; in the same namespace, a name that extends it (`pow_lt_pow` → `pow_lt_pow_right₀`) or lies within edit
  distance two.
* **premises** — the theorems of the library most relevant to a statement, by the constants they share with it,
  weighted by rarity (a MePo-style filter, BUILD-SOFTWARE §5 item 2): the score of a theorem is the weight of the
  constants it shares with the statement, times the fraction of its own weight that is shared. Instances,
  internal, private and deprecated names are left out.

The index is built once per kernel process, on first use, from the environment the process loaded. Nothing here is
a judgment: a resolved name or a retrieved premise is a suggestion, and only a candidate the kernel accepts counts.
-/

open Lean

namespace GaiMua.Attack

/-- The last component of a name, as a string. -/
def lastOf : Name → String
  | .str _ s => s
  | _ => ""

/-- A name a proposer may use: not internal, private, deprecated, an instance or an auxiliary declaration. -/
def visible (env : Environment) (n : Name) : Bool :=
  !n.isAnonymous && !n.isInternalDetail && !isPrivateName n && !Linter.isDeprecated env n
    && !Meta.isInstanceCore env n && !isAuxRecursor env n && !isNoConfusion env n

structure LibraryIndex where
  /-- every theorem with the constants of its type (instances removed, each constant once) -/
  thms : Array (Name × Array Name)
  /-- in how many theorem types each constant occurs -/
  df : Std.HashMap Name Nat
  /-- visible names by their last component -/
  byLast : Std.HashMap String (List Name)
  /-- visible names by their namespace -/
  byPrefix : Std.HashMap Name (List Name)

def LibraryIndex.weight (ix : LibraryIndex) (c : Name) : Float :=
  Float.log ((ix.thms.size.toFloat + 1) / ((ix.df.getD c 0).toFloat + 1))

/-- The constants of a type that carry meaning: instances and internal names are dropped. -/
def meaningful (env : Environment) (e : Expr) : Array Name :=
  let cs := e.getUsedConstants.filter fun c => !Meta.isInstanceCore env c && !c.isInternalDetail
  cs.foldl (fun (acc : Array Name) c => if acc.contains c then acc else acc.push c) #[]

def LibraryIndex.build (env : Environment) : LibraryIndex :=
  env.constants.fold (init := { thms := #[], df := {}, byLast := {}, byPrefix := {} }) fun ix n ci =>
    if !visible env n then ix else
    let ix := { ix with
      byLast := ix.byLast.insert (lastOf n) (n :: ix.byLast.getD (lastOf n) [])
      byPrefix := ix.byPrefix.insert n.getPrefix (n :: ix.byPrefix.getD n.getPrefix []) }
    match ci with
    | .thmInfo t =>
      let cs := meaningful env t.type
      { ix with thms := ix.thms.push (n, cs), df := cs.foldl (fun m c => m.insert c (m.getD c 0 + 1)) ix.df }
    | _ => ix

initialize indexRef : IO.Ref (Option LibraryIndex) ← IO.mkRef none

/-- The index of this process's environment, built on first use. -/
def libraryIndex (env : Environment) : IO LibraryIndex := do
  if let some ix ← indexRef.get then return ix
  let ix := LibraryIndex.build env
  indexRef.set (some ix)
  return ix

/-! ## resolve -/

/-- Current candidates for a name the library does not have, best first, at most `k`. -/
def resolveName (env : Environment) (ix : LibraryIndex) (n : Name) (k : Nat := 5) : List Name := Id.run do
  if let some new := Linter.getDeprecatedNewName env n then
    return [new]
  let last := lastOf n
  if last.isEmpty then return []
  let elsewhere := (ix.byLast.getD last []).filter (· != n)
  let siblings := ix.byPrefix.getD n.getPrefix []
  let extends_ := siblings.filter fun m => let l := lastOf m; l != last && l.startsWith last
  let extends_ := extends_.toArray.qsort (fun a b => (lastOf a).length < (lastOf b).length) |>.toList
  let near := siblings.filterMap fun m =>
    let l := lastOf m
    if l == last then none else (EditDistance.levenshtein last l 2).map (·, m)
  let near := near.toArray.qsort (fun a b => a.1 < b.1) |>.toList.map (·.2)
  let mut out : List Name := []
  for m in elsewhere.take 3 ++ extends_.take 3 ++ near do
    if !out.contains m then out := out ++ [m]
  return out.take k

/-! ## premises -/

/-- The meaningful constants of a statement, elaborated as `def GaiMuaIdx.s : Prop := (statement)`. -/
def statementConstants (env : Environment) (stmt : String) (opens : List String) : IO (Except String (Array Name)) := do
  if let .error e := Parser.runParserCategory (← scopedEnv env opens) `term stmt then
    return .error s!"the statement is not one Lean term: {e}"
  let openLine := if opens.isEmpty then "" else "open " ++ String.intercalate " " opens ++ " in\n"
  let src := s!"{openLine}def GaiMuaIdx.s : Prop := (\n{stmt}\n)\n"
  let (env', msgs) ← Elab.process src env {} (fileName := "<gaimua-index>")
  if msgs.hasErrors then return .error "the statement does not elaborate"
  let some (.defnInfo d) := env'.find? `GaiMuaIdx.s | return .error "the statement does not elaborate"
  return .ok ((meaningful env' d.value).filter fun c => env.contains c)

/-- The `k` theorems most relevant to the constants `q`, with their scores. -/
def rankPremises (ix : LibraryIndex) (q : Array Name) (k : Nat) : Array (Name × Float) := Id.run do
  let qs : NameSet := q.foldl (·.insert ·) {}
  let mut top : Array (Name × Float) := #[]
  for (n, cs) in ix.thms do
    let mut shared := 0.0
    let mut own := 0.0
    for c in cs do
      let w := ix.weight c
      own := own + w
      if qs.contains c then shared := shared + w
    if shared == 0.0 then continue
    let score := shared * (shared / (own + 1e-9))
    if top.size < k || score > (top.back?.map (·.2)).getD 0.0 then
      top := (top.push (n, score)).qsort (fun a b => a.2 > b.2)
      if top.size > k then top := top.pop
  return top

/-- The signature of a declaration as Lean prints it (`name (binders) : type`), or its name if printing fails. -/
def signature (env : Environment) (n : Name) : IO String := do
  let ctx : Core.Context := { fileName := "<gaimua-index>", fileMap := default, maxHeartbeats := 2000000 }
  try
    let (f, _, _) ← (PrettyPrinter.ppSignature n).toIO ctx { env }
    return toString f.fmt
  catch _ => return toString n

end GaiMua.Attack
