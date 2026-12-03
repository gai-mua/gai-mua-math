module

public meta import Lean.Elab.Command

/-!
# Requirement binding

`@[gaimua_req "GM-STS-003"]` binds a declaration to one or more requirement identifiers of the frozen
*GAI-MUA: The Engineering Specification* v1.0.0. The binding is the implementing-module column of the traceability
matrix (Chapter 98, `TraceabilityRow.implementing_modules`); the matrix generator reads it from the environment, so
the column is never written by hand (`[GM-CNF-015]`). Only the form of an identifier is checked here; whether it
names a clause of the edition is checked by the matrix generator, which fails on an orphaned row.
-/

public meta section

namespace GaiMua

open Lean

syntax (name := gaimua_req) "gaimua_req" (ppSpace str)+ : attr

/-- `GM-` followed by two or three capital letters, a hyphen and three digits. -/
def isRequirementId (s : String) : Bool :=
  match s.splitOn "-" with
  | [p, fam, num] =>
    p == "GM" && (fam.length == 2 || fam.length == 3) && fam.all Char.isUpper &&
      num.length == 3 && num.all Char.isDigit
  | _ => false

initialize gaimuaReqAttr : ParametricAttribute (Array String) ←
  registerParametricAttribute {
    name := `gaimua_req
    descr := "binds a declaration to requirement identifiers of the GAI-MUA specification"
    getParam := fun _ stx => do
      match stx with
      | `(attr| gaimua_req $ids:str*) =>
        let ids := ids.map (·.getString)
        for i in ids do
          unless isRequirementId i do
            throwError "gaimua_req: '{i}' is not a requirement identifier of the form GM-XXX-000"
        return ids
      | _ => throwError "gaimua_req: expected one or more string literals"
  }

/-- The requirement identifiers bound to a declaration, if any. -/
def requirementsOf (env : Environment) (n : Name) : Array String :=
  (gaimuaReqAttr.getParam? env n).getD #[]

end GaiMua
