import GaiMua.Engine.Server.Kernel

/-!
`gaimua-kernel [--import MODULE]... [--mathlib-rev REV]`

Loads the pinned environment (by default the library `GaiMua`) and serves JSON-RPC 2.0 on standard input and
output until standard input closes. See `GaiMua.Engine.Server.Kernel`.
-/

open Lean GaiMua

structure Args where
  imports : Array Name := #[]
  rev : String := TrustedBase.mathlibRev
  authorityKeys : Option String := none

partial def parseArgs : List String → Args → Except String Args
  | [], a => .ok a
  | "--import" :: m :: rest, a => parseArgs rest { a with imports := a.imports.push m.toName }
  | "--mathlib-rev" :: r :: rest, a => parseArgs rest { a with rev := r }
  | "--authority-keys" :: f :: rest, a => parseArgs rest { a with authorityKeys := some f }
  | x :: _, _ => .error s!"unknown argument {x}"

/-- The pinned authority keys: a JSON file `{"keys": ["<64 hex>", …]}`; a malformed file stops the kernel. -/
def loadKeys (f : Option String) : IO (List String) := do
  let some f := f | return []
  let j : GaiMua.Json ← match GaiMua.Json.parse (← IO.FS.readFile f) with
    | Except.ok j => pure j
    | Except.error e => throw (IO.userError s!"authority keys: {e.code}")
  let keys := ((GaiMua.Json.getArr? j "keys").getD []).filterMap fun | GaiMua.Json.str s => some s | _ => none
  if keys.any (fun k => k.length != 64 || (Hex.decode k).isNone) then
    throw (IO.userError "authority keys: each key is 32 bytes of lowercase hexadecimal")
  return keys

unsafe def main (argv : List String) : IO UInt32 := do
  let args ← match parseArgs argv {} with
    | .ok r => pure r
    | .error e => IO.eprintln e; return 2
  let imports := if args.imports.isEmpty then #[`GaiMua] else args.imports
  let rev := args.rev
  let authorities ← loadKeys args.authorityKeys
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (imports.map fun m => { module := m }) {} (loadExts := true) (leakEnv := true)
  let (info, hash, fp) ← Kernel.buildInfo env imports rev authorities
  let st : Kernel.State := { env, imports, info, hash, fingerprint := fp, authorities }
  Kernel.loop st (← IO.getStdin) (← IO.getStdout)
  return 0
