import GaiMua.Core.Bytes.Frame
import GaiMua.Core.Bytes.Descriptor
import GaiMua.Records

/-!
# The Lean side of the shared vectors (§19.4, `[GM-ART-018]`; Appendix B round trip)

`lake exe gaimua-vectors CANONICAL.json RECORDS.json REPORT.json` runs every published vector through the Lean
implementation, compares each result with the published expectation, writes the report and exits 0 exactly when
every vector agrees. The Python implementation runs the same files (`tests/conformance`); agreement of both with
the published expectations is the cross-implementation agreement of §19.4.
-/

open GaiMua

structure Tally where
  pass : Nat := 0
  failures : Array String := #[]

def Tally.check (t : Tally) (sect id : String) (ok : Bool) (detail : String) : Tally :=
  if ok then { t with pass := t.pass + 1 } else { t with failures := t.failures.push s!"{sect}/{id}: {detail}" }

def arr (j : Json) (k : String) : List Json := (j.getArr? k).getD []
def str (j : Json) (k : String) : String := (j.getStr? k).getD ""

def outcome {α : Type} (r : Ncb1.R α) (f : α → String) : String :=
  match r with
  | .ok a => f a
  | .error e => "REJECT:" ++ e.code

def bytesOf (b : ByteArray) : String := Hex.encode b

def runSha (t : Tally) (v : Json) : Tally :=
  let input := v.get? "input" |>.getD .null
  let data : ByteArray :=
    match input.getStr? "ascii" with
    | some s => s.toUTF8
    | none =>
      let s := (input.getStr? "repeat").getD ""
      let n := ((input.getInt? "count").getD 0).toNat
      String.join (List.replicate n s) |>.toUTF8
  let got := Hex.encode (Sha256.hash data)
  t.check "sha256" (str v "id") (got == str v "expected") got

def runJcs (t : Tally) (v : Json) : Tally :=
  let got := match Json.parse (str v "input") with
    | .ok j => Json.canonical j
    | .error e => "REJECT:" ++ e.code
  let want := match v.getStr? "expected" with
    | some e => e
    | none => "REJECT:" ++ str v "reject"
  t.check "jcs" (str v "id") (got == want) got

def runNfc (t : Tally) (v : Json) : Tally :=
  let got := Unicode.nfc (str v "input")
  t.check "nfc" (str v "id") (got == str v "expected") (got.toList.map (·.toNat) |>.toString)

def encodeDesc (d : Json) : Ncb1.R ByteArray := do
  let v ← Descriptor.read d
  Ncb1.encode v

def runEncode (t : Tally) (v : Json) : Tally :=
  let got := outcome (encodeDesc ((v.get? "value").getD .null)) bytesOf
  let want := match v.getStr? "expected" with
    | some e => e
    | none => "REJECT:" ++ str v "reject"
  t.check "ncb1_encode" (str v "id") (got == want) got

def runDecode (t : Tally) (v : Json) : Tally :=
  let h := str v "hex"
  let got := match Hex.decode h with
    | none => "BAD-HEX"
    | some b => outcome (do let x ← Ncb1.decode b (str v "policy"); Ncb1.encode x) bytesOf
  let want := match v.getStr? "reject" with
    | some c => "REJECT:" ++ c
    | none => h
  t.check "ncb1_decode" (str v "id") (got == want) got

def runPair (t : Tally) (v : Json) : Tally :=
  let a := outcome (encodeDesc ((v.get? "a").getD .null)) bytesOf
  let b := outcome (encodeDesc ((v.get? "b").getD .null)) bytesOf
  t.check "ncb1_pairs" (str v "id") (a == str v "a_hex" && b == str v "b_hex" && a != b) s!"{a} / {b}"

def runFrame (t : Tally) (v : Json) : Tally :=
  let sd := (Hex.decode (str v "schema_digest")).getD ByteArray.empty
  let pay := (Hex.decode (str v "payload_hex")).getD ByteArray.empty
  let fr := Frame.frame (str v "domain") (str v "schema_id") sd (str v "profile") pay
  let got := outcome fr fun f => bytesOf f ++ "|" ++ Hex.encode (Sha256.hash f)
  let want := match v.getStr? "reject" with
    | some c => "REJECT:" ++ c
    | none => str v "frame_hex" ++ "|" ++ str v "expected"
  t.check "frames" (str v "id") (got == want) got

def runRecords (t : Tally) (doc : Json) : Tally := Id.run do
  let table : Std.HashMap String Records.RecordEntry :=
    Records.allEntries.foldl (fun m e => m.insert e.candId e) {}
  let mut t := t
  for e in arr doc "entries" do
    let id := str e "cand_id"
    match table.get? id with
    | none => t := t.check "records" id false "no generated Lean type"
    | some entry =>
      let pos := match entry.roundTrip ((e.get? "positive").getD .null) with
        | .ok j => some (Json.canonical j)
        | .error _ => none
      let want := e.getStr? "positive_canonical"
      t := t.check "records" (id ++ "+") (pos == want) (pos.getD "REJECTED")
      match e.get? "negative" with
      | some neg =>
        let refused := match entry.roundTrip neg with
          | .ok _ => false
          | .error _ => true
        let wantRefused := match e.get? "negative_refused" with
          | some (.bool b) => b
          | _ => true
        t := t.check "records" (id ++ "-") (refused == wantRefused) s!"refused={refused}"
      | none => pure ()
  return t

def main (args : List String) : IO UInt32 := do
  let [canonPath, recordsPath, reportPath] := args
    | IO.eprintln "usage: gaimua-vectors CANONICAL.json RECORDS.json REPORT.json"; return 2
  let canon ← match Json.parse (← IO.FS.readFile canonPath) with
    | .ok j => pure j
    | .error e => IO.eprintln s!"{canonPath}: {e.code} {e.detail}"; return 2
  let recs ← match Json.parse (← IO.FS.readFile recordsPath) with
    | .ok j => pure j
    | .error e => IO.eprintln s!"{recordsPath}: {e.code} {e.detail}"; return 2
  let mut t : Tally := {}
  -- the registries the two implementations must share
  let doms := (arr canon "domains").filterMap fun
    | .arr [.str d, .str p] => some (d, p)
    | _ => none
  t := t.check "registry" "domains" (doms == Frame.domains) "domain registry differs"
  let legacy := (arr canon "legacy_domains").filterMap fun
    | .str s => some s
    | _ => none
  t := t.check "registry" "legacy" (legacy == Frame.legacyDomains) "legacy domains differ"
  let uni := (canon.get? "unicode").getD .null
  t := t.check "registry" "unicode" (str uni "version" == UnicodeData.version && str uni "digest" == UnicodeData.digest)
    "unicode tables differ"
  for v in arr canon "sha256" do t := runSha t v
  for v in arr canon "jcs" do t := runJcs t v
  for v in arr canon "nfc" do t := runNfc t v
  for v in arr canon "ncb1_encode" do t := runEncode t v
  for v in arr canon "ncb1_decode" do t := runDecode t v
  for v in arr canon "ncb1_pairs" do t := runPair t v
  for v in arr canon "frames" do t := runFrame t v
  t := runRecords t recs
  -- one receipt per section, naming the requirements the section's vectors check (Chapter 98: a verdict is
  -- recorded only from a test that names its requirement)
  let sections : List (String × List String) := [
    ("registry", ["GM-ART-018"]), ("sha256", ["GM-ART-016"]), ("jcs", ["GM-ART-012", "GM-ART-015"]),
    ("nfc", ["GM-ART-017"]), ("ncb1_encode", ["GM-ART-013", "GM-ART-015", "GM-ART-018"]),
    ("ncb1_decode", ["GM-ART-013"]), ("ncb1_pairs", ["GM-ART-013", "GM-ART-018"]),
    ("frames", ["GM-ART-012", "GM-ART-014"]), ("records", [])]
  let receipts := sections.map fun (s, reqs) =>
    let failed := t.failures.any fun f => f.startsWith (s ++ "/")
    Json.obj [("ref", .str s!"lean-vectors::{s}"), ("outcome", .str (if failed then "failed" else "passed")),
      ("requirements", .arr (reqs.map Json.str))]
  let report := Json.obj [
    ("implementation", .str "lean"), ("toolchain", .str Lean.versionString),
    ("passed", .int t.pass), ("failed", .int t.failures.size),
    ("failures", .arr (t.failures.toList.map Json.str)), ("receipts", .arr receipts)]
  IO.FS.writeFile reportPath (Json.canonical report ++ "\n")
  IO.println s!"lean vectors: {t.pass} agree, {t.failures.size} diverge"
  for f in t.failures.toList.take 20 do IO.println s!"  {f}"
  return if t.failures.isEmpty then 0 else 1
