import GaiMua.Engine.Server.JudgeSearch
import GaiMua.Core.Contracts.Runner

/-!
# The `judge` method for the contract runner (Chapter 56)

* `contract_hash` — the hash of a contract's register row (`GaiMua.Contracts.Runner.contractHash`).
* `contract_consume` — a consumer's check of an outcome: its envelope and its provenance (`judgeProvenance`).
* `contract_suite` — the suite check over every bound contract (`judgeSuite`).
* `contract_verdict` — the four-valued verdict of each contract from its controls (`verdict`).
* `contract_render` — a rendered contract against the frozen ledger's nine field values (`renderMatches`).
* `contract_reading` — the reading of a verdict (`readVerdict`).
-/

namespace GaiMua.JudgeRunner

open GaiMua.Judge GaiMua.JudgeContracts GaiMua.JudgeUniverse GaiMua.JudgeTre GaiMua.Contracts.Runner

def controlsOf (j : Json) : Controls :=
  ⟨str j "id", boolOf j "positive", boolOf j "negative", str j "negative_claim", boolOf j "boundary",
    boolOf j "envelope", boolOf j "provenance"⟩

def ofRef (r : Except Check.Refusal Unit) : Json :=
  match r with
  | .ok () => success
  | .error e => reject e.code e.field e.detail

def route? (p : Json) : Option Json :=
  match str p "judgment" with
  | "contract_hash" => some (match contractHash (str p "contract_id") with
    | some h => value (.obj [("contract_hash", .str h)])
    | none => reject "F-ALG-COMPONENT-ABSENT" "contract_id" "not a contract of the frozen catalogue")
  | "contract_consume" => some (ofRef (judgeProvenance (sub p "outcome") (str p "request_digest")))
  | "contract_suite" => some (ofR "suite" (judgeSuite (pairsOf ((p.get? "prohibited").getD .null) "id" "conclusion")
      ((JudgeSearch.arr ((p.get? "controls").getD .null)).map controlsOf)) fun () => success)
  | "contract_verdict" => some (let ks := (JudgeSearch.arr ((p.get? "controls").getD .null)).map controlsOf
      value (.obj [("verdicts", .arr (Contracts.register.map fun c =>
        .obj [("id", .str c.id), ("verdict", .str (verdict c (ks.find? (·.id == c.id))).tag)]))]))
  | "contract_render" => some (ofR "render" (renderMatches (pairsOf ((p.get? "ledger").getD .null) "field" "value")
      (pairsOf ((p.get? "rendered").getD .null) "field" "value")) fun () => success)
  | "contract_reading" => some (ofR "reading" (readVerdict (str p "reading")) fun () => success)
  | "receipt_audit" => some (ofR "audit" (auditReceipt (str p "producer_implementation") (str p "auditor_implementation"))
      fun () => success)
  | _ => none

def judgments : List String :=
  ["contract_hash", "contract_consume", "contract_suite", "contract_verdict", "contract_render", "contract_reading",
   "receipt_audit"]

def routeAll (p : Json) (kernelHash : String) (authorities : List String) : Json :=
  (route? p).getD (JudgeSearch.routeAll p kernelHash authorities)

end GaiMua.JudgeRunner
