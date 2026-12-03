import Lean

/-!
# One tactic step on a proof state (ring R2; M3.5-3, the step mode of the local attack engine)

A step-level proposer (M3.5-PLAN §2.3) reads a tactic state and returns one tactic. `step` runs the accepted prefix
and the new tactic on a statement and reports what happened: the remaining goals, pretty-printed in the form the
proposer reads; that no goal remains; that the new tactic failed, with Lean's message; or that the budget ran out.

The state is not kept between requests. Each request elaborates `theorem GaiMuaStep.t : (statement) := by` with the
whole prefix and the new tactic, from the same base environment, so the answer depends only on the request and can be
replayed. The prefix of an earlier request was accepted, so an error other than the unsolved goals of the theorem
belongs to the new tactic.

Nothing here is a judgment. The environment of the elaboration is discarded; a step that leaves no goal is a
**candidate**, and only the kernel's `check` of the assembled proof decides whether it is a proof
(`[GM-FML-003]`: an untrusted proposal service does not affect the acceptance relation).
-/

open Lean

namespace GaiMua.Attack

/-- What one step did. -/
inductive StepOutcome where
  /-- The tactics ran; these goals remain (each pretty-printed, hypotheses then `⊢ target`). -/
  | goals (gs : List String)
  /-- The tactics ran and no goal remains: a candidate proof, still to be checked by the kernel. A search tactic
  (`exact?`, `apply?`, `simp?`, `aesop?`) also reports what it found ("Try this: …"), so the proof can be written
  without the search. -/
  | noGoals (suggestions : List String)
  /-- The new tactic failed; Lean's messages, at most five. -/
  | failed (errors : List String)
  /-- The heartbeat budget ran out. -/
  | timeout
  /-- The request is malformed: a statement or a tactic that is not one Lean term or one tactic. -/
  | malformed (detail : String)

def StepOutcome.tag : StepOutcome → String
  | .goals _ => "Goals"
  | .noGoals _ => "NoGoals"
  | .failed _ => "Failed"
  | .timeout => "Timeout"
  | .malformed _ => "Malformed"

/-- The marker Lean puts before the goals a tactic block left open. -/
def unsolvedMarker : String := "unsolved goals"

/-- The goals of an "unsolved goals" message: the text after the marker, split at blank lines. -/
def goalsOf (msg : String) : List String :=
  let body := (msg.drop unsolvedMarker.length).toString.trimAscii.toString
  (body.splitOn "\n\n").filterMap fun g =>
    let g := g.trimAscii.toString
    if g.isEmpty then none else some g

/-- Indent every line of a tactic by two spaces, so a multi-line tactic stays inside the `by` block. -/
def indent (tac : String) : String :=
  String.intercalate "\n" ((tac.splitOn "\n").map ("  " ++ ·))

/-- The suggestions of a "Try this" message, one per line, without the `[apply]` marker. -/
def suggestionsOf (msg : String) : List String :=
  match msg.splitOn "Try this:" with
  | _ :: rest@(_ :: _) =>
    (String.intercalate "Try this:" rest).splitOn "\n" |>.filterMap fun l =>
      let l := l.trimAscii.toString
      let l := if l.startsWith "[apply]" then (l.drop 7).toString.trimAscii.toString else l
      let l := if l.startsWith "• " then (l.drop 2).toString.trimAscii.toString else l
      if l.isEmpty then none else some l
  | _ => []

def isBudget (e : String) : Bool :=
  (e.splitOn "heartbeats").length > 1 || (e.splitOn "timeout").length > 1

/-- `env` with the scoped notation of `opens` active, for parsing a request the way it will be elaborated
(`n !` is notation of `open Nat`). Elaboration itself opens the namespaces in the source. -/
def scopedEnv (env : Environment) (opens : List String) : IO Environment := do
  if opens.isEmpty then return env
  let ctx : Core.Context := { fileName := "<gaimua-scope>", fileMap := default }
  let (_, s) ← (opens.forM fun ns => activateScoped ns.toName : CoreM Unit).toIO ctx { env }
  return s.env

/-- Run the prefix and the new tactic (the last of `tactics`) on `stmt` in `env`. -/
def step (env : Environment) (stmt : String) (opens : List String) (tactics : List String) (hb : Int) :
    IO StepOutcome := do
  let penv ← scopedEnv env opens
  if let .error e := Parser.runParserCategory penv `term stmt then
    return .malformed s!"the statement is not one Lean term: {e}"
  for t in tactics do
    if let .error e := Parser.runParserCategory penv `tactic t then
      return .malformed s!"not one tactic: {e}"
  let openLine := if opens.isEmpty then "" else "open " ++ String.intercalate " " opens ++ " in\n"
  let body := String.intercalate "\n" (tactics.map indent)
  let src := s!"set_option maxHeartbeats {hb} in\n{openLine}theorem GaiMuaStep.t : (\n{stmt}\n) := by\n{body}\n"
  let (_, msgs) ← Elab.process src env {} (fileName := "<gaimua-step>")
  let mut errs : List String := []
  let mut tips : List String := []
  for m in msgs.toList do
    let s ← m.data.toString
    if m.severity == .error then errs := errs ++ [s]
    else if (s.splitOn "Try this:").length > 1 then tips := tips ++ suggestionsOf s
  if errs.isEmpty then return .noGoals tips
  if errs.any isBudget then return .timeout
  match errs with
  | [e] =>
    if e.startsWith unsolvedMarker then return .goals (goalsOf e)
    return .failed [e]
  | _ =>
    let others := errs.filter (!·.startsWith unsolvedMarker)
    return .failed (others.take 5)

end GaiMua.Attack
