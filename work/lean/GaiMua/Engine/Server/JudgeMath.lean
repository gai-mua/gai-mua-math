import GaiMua.Engine.Server.Judge
import GaiMua.Core.Licence.Table
import GaiMua.Core.Licence.Records
import GaiMua.Core.Licence.Obligations
import GaiMua.Core.Math.Category
import GaiMua.Core.Math.Site
import GaiMua.Core.Math.Descent
import GaiMua.Core.Contracts.Registry
import GaiMua.Engine.Server.JudgeTopos
import GaiMua.Engine.Server.JudgeDiscovery
import GaiMua.Engine.Server.JudgeLayers
import GaiMua.Engine.Server.JudgeLinear
import GaiMua.Engine.Server.JudgeAttack
import GaiMua.Engine.Server.JudgeDiscover
import GaiMua.Engine.Server.JudgeDcy
import GaiMua.Engine.Server.JudgeCjg
import GaiMua.Engine.Server.JudgePromote
import GaiMua.Engine.Server.JudgeRmd
import GaiMua.Engine.Server.JudgeEvolution
import GaiMua.Engine.Server.JudgeAha
import GaiMua.Engine.Server.JudgeLadder

/-!
# The `judge` method for Parts II, IV and VII: the licence gate, the record shapes and the mathematical judgments

The judgments of the mathematical substrate (Part II), the topos-native kernel (Part IV) and the algorithm contracts
(Part VII) are routed here; every other judgment falls through to `GaiMua.Judge.route`. As there, the router only
reads the inputs; every decision is made by a function of `GaiMua.Core`.
-/

namespace GaiMua.JudgeMath

open GaiMua.Judge

/-- The licence gate: the rule named by `rule`, its hypotheses discharged by checked receipts (D31). `O` supplies
the statements re-checked in this request, the router for re-running certificates, and the pinned authority keys. -/
def licenceWith (O : Licence.Oracles) (p : Json) : Json :=
  match Licence.Table.find? (str p "rule") with
  | none => reject "F-KER-OP-NOT-PERMITTED" "rule" s!"there is no licence rule '{str p "rule"}'"
  | some r =>
    if (p.get? "discharged").isSome then
      reject r.code "discharged" "a hypothesis is discharged by a checked receipt, not by naming it"
    else
    let rs := (p.getArr? "receipts").getD []
    let t := str p "target"
    let e := str p "epoch"
    match Licence.grantReceipts O Licence.Obligations.registry r t e rs with
    | .ok () => value (.obj [("rule", .str r.id), ("clauses", .arr (r.clauses.map .str)),
        ("discharged_by", .arr (r.requires.map fun h =>
          .obj [("obligation", .str h), ("receipt", match rs.find? (fun j => Licence.text j "obligation" == h &&
              (Licence.receiptOk O Licence.Obligations.registry r.id t e h j).isOk) with
            | some j => (j.get? "receipt_id").getD .null
            | none => .null)]))])
    | .error (c, d) => reject c "receipts" d

/-- A record of Parts II, IV or VII against its shape. -/
def record (p : Json) : Json :=
  match Licence.Records.find? (str p "shape") with
  | none => reject "F-KER-OP-NOT-PERMITTED" "shape" s!"there is no record shape '{str p "shape"}'"
  | some sh =>
    match Check.check sh (sub p) with
    | .ok () => success
    | .error e => reject e.code e.field e.detail

def natJ (n : Nat) : Json := .int n
def natsJ (l : List Nat) : Json := .arr (l.map natJ)
def ofR {α : Type} (field : String) (r : Finite.R α) (f : α → Json) : Json :=
  match r with
  | .ok a => f a
  | .error (c, d) => reject c field d

/-! ## Chapter 10 -/

def category (p : Json) : Except Json Category.FinCat :=
  match Category.Presentation.ofWire (str p "presentation") with
  | none => .error (reject "F-CAT-UNTYPED-GRAPH" "presentation" "a category declares its presentation")
  | some pr =>
    match Category.requireExplicit (str p "procedure") pr with
    | .error (c, d) => .error (reject c "presentation" d)
    | .ok () =>
      match Category.ofJson (sub p "category") with
      | .error e => .error (reject e.code e.field e.detail)
      | .ok c =>
        match Category.validate c with
        | .error (code, d) => .error (reject code "category" d)
        | .ok () => .ok c

def finiteCategory (p : Json) : Json :=
  match category p with
  | .error j => j
  | .ok c => value (.obj [("objects", natsJ c.objects), ("arrows", natJ c.arrows.length),
      ("verified", .arr [.str "typed", .str "units", .str "total", .str "unital", .str "associative"])])

def arrowJ (a : Category.Arrow) : Json := .obj [("id", natJ a.id), ("source", natJ a.src), ("target", natJ a.tgt)]

def limitJ (diagram : String) : Category.LimitAnswer → Json
  | .limit o p q => .obj [("kind", .str "limit"), ("object", natJ o), ("cone", .arr [arrowJ p, arrowJ q]),
      ("equality_strength", .str "UniqueIsomorphism")]
  | .obligation c e u n => .obj [("kind", .str "UniversalPropertyObligation"), ("construction", .str c),
      ("diagram_ref", .str diagram),
      ("existence_obligation", .str e), ("uniqueness_obligation", .str u),
      ("naturality_obligations", .arr (n.map .str)), ("equality_strength", .str "UniqueIsomorphism")]

def pullback (p : Json) : Json :=
  match category p with
  | .error j => j
  | .ok c =>
    match Site.natList ((p.get? "cospan").getD .null) with
    | [f, g] =>
      match c.arrow? f, c.arrow? g with
      | some fa, some ga =>
        if fa.tgt != ga.tgt then reject "F-CAT-UNTYPED-GRAPH" "cospan" "the two arrows have different codomains"
        else value (limitJ s!"cospan ({f}, {g})" (Category.pullbackOf c fa ga))
      | _, _ => reject "F-CAT-UNTYPED-GRAPH" "cospan" "an arrow of the cospan is not in the category"
    | _ => reject "F-CAT-UNTYPED-GRAPH" "cospan" "a cospan is two arrows"

def pathObligation (j : Json) : Category.PathObligation :=
  ⟨(j.getStr? "id").getD "", Site.natList ((j.get? "left").getD .null), Site.natList ((j.get? "right").getD .null),
   j.getStr? "receipt"⟩

def commuting (p : Json) : Json :=
  let c : Option Category.FinCat := match p.get? "category" with
    | some _ => (category p).toOption
    | none => none
  let obs := ((p.getArr? "obligations").getD []).map pathObligation
  ofR "obligations" (Category.reportCommuting c obs) fun _ =>
    value (.obj [("commutes", .bool true), ("discharged", .arr (obs.map (.str ·.id)))])

def reindex (p : Json) : Json :=
  ofR "choice_level" (Category.reindex (p.getStr? "choice_level") (strs p "extra_obligations")) fun l =>
    value (.obj [("choice_level", .str (match l with | .property => "Property" | .chosen => "Chosen" | .split => "Split")),
      ("extra_obligations", .arr (l.extra.map .str)), ("status", .str "O")])

/-! ## Chapter 12 -/

def poset (p : Json) : Json :=
  let P := Site.posetOf (sub p)
  ofR "le" (Site.validatePoset P) fun _ => value (.obj [("objects", natsJ P.objects), ("thin", .bool true)])

def withSite (p : Json) (k : Site.FinSite → Json) : Json :=
  match Site.siteOfJson (sub p "site") with
  | .error (c, d) => reject c "site" d
  | .ok S => k S

def site (p : Json) : Json := withSite p fun S =>
  value (.obj [("presentation", .str S.presentation.name), ("objects", natsJ S.poset.objects),
    ("verified", .arr [.str "maximality", .str "pullback_stability", .str "local_character"])])

def criterion (p : Json) : Option Site.Criterion :=
  match str p "criterion" with
  | "Equalizer" => some .equalizer
  | "Sieve" => some .sieve
  | _ => none

def sheaf (p : Json) : Json :=
  match criterion p with
  | none => reject "F-SIT-PRESENTATION-UNRECORDED" "criterion" "the criterion is Equalizer or Sieve"
  | some c =>
    match Site.siteOfJson (sub p "site") with
    | .error (code, d) => reject (if code == "F-SIT-SITE-UNCONSTRUCTED" then code else "F-SIT-UNVALIDATED-SITE") "site"
        s!"unsupported: the site is not validated ({d})"
    | .ok S =>
      ofR "presheaf" (Site.checkSheaf S (Site.presheafOf (sub p "presheaf")) c) fun (v, f) =>
        if bool p "assert_sheaf" && v != .sheaf then
          match f with
          | some (u, [], _, n) => reject "F-SIT-EMPTY-COVER" "presheaf"
              s!"the empty cover of {u} requires exactly one global section; there are {n}"
          | some (u, g, t, n) => reject "F-SIT-SHEAF-CONDITION-FAILS" "presheaf"
              s!"the matching family {t} on the sieve {g} of {u} has {n} amalgamations, not exactly one"
          | none => reject "F-SIT-SHEAF-CONDITION-FAILS" "presheaf" "the presheaf is not a sheaf"
        else value (.obj [("criterion", .str (str p "criterion")), ("verdict", .str v.name),
          ("failing_family", match f with
            | some (u, g, t, n) => .obj [("object", natJ u), ("sieve", natsJ g), ("family", natsJ t),
                ("amalgamations", natJ n)]
            | none => .null),
          ("scope", .obj [("site", .str "the site submitted"), ("covers", .str "every covering sieve of it")])])

def sheafify (p : Json) : Json := withSite p fun S =>
  ofR "site" (Site.sheafify S (Site.presheafOf (sub p "presheaf")) (bool p "finite")) fun
    | .constructed X => value (.obj [("kind", .str "Construction"), ("construction", .str "plus-plus"),
        ("sections", .arr (X.sections.map fun (u, l) => .obj [("object", natJ u), ("elements", natsJ l)])),
        ("verdict", .str (Site.sheafVerdict S X .sieve).1.name)])
    | .obligation c e u => value (.obj [("kind", .str "UniversalPropertyObligation"), ("construction", .str c),
        ("existence_obligation", .str e), ("uniqueness_obligation", .str u)])

def collapse (p : Json) : Json := withSite p fun S =>
  let u := nat p "object"
  let s := Site.natList ((p.get? "sieve").getD .null)
  if !Site.isClosed S u s then reject "F-SIT-TRUTH-COLLAPSED" "sieve" "a truth value is a closed sieve"
  else ofR "sieve" (Site.collapse S u s) fun b => value (.bool b)


/-! ## Chapter 13 -/

def ratJ (q : Rat) : Json := Descent.ratJ q

def descent (p : Json) : Json :=
  let D := Descent.datumOf (sub p "datum")
  match Descent.formation D with
  | .error (c, d) => reject c "datum" d
  | .ok () =>
    match Descent.coherence D with
    | some (i, j, k, d) => reject "F-DSC-DEFECT-NONVANISHING" "comparisons"
        s!"the defect on the triple overlap ({i}, {j}, {k}) is the automorphism x ↦ {d.num}/{d.den}·x of x_{i}, not the identity"
    | none =>
      let eff := if (p.getStr? "fragment").getD "finite" == "finite" then Descent.effectivity D
        else .undetermined "outside the effective fragment: a cited theorem with discharged hypotheses is required"
      let coh := Json.obj [("status", .str "Discharged"), ("checked_through", natJ 2), ("open_from", natJ 3)]
      let base := [("formation", Json.str "Discharged"), ("coherence", coh)]
      match eff with
      | .effective μ =>
        value (.obj (base ++ [("effectivity", .str "Effective"),
          ("global_object", .obj [("trivialisation", .arr (μ.map fun (i, m) => .arr [natJ i, ratJ m]))])]))
      | .notEffective w h =>
        if bool p "request_global" then
          reject "F-DSC-COHERENCE-AS-EFFECTIVITY" "datum"
            "the datum is coherent and not effective: the holonomy of a closed walk in the nerve is not 1, so no global object exists"
        else
          let steps := (w.zip w.tail).map fun (a, b) => Json.arr [natJ a, natJ b]
          value (.obj (base ++ [("effectivity", .str "NotEffective"),
            ("obstruction", .obj [("degree", natJ 1), ("coefficient_system", .str "GL1(Q) on the charts of the cover"),
              ("support", .arr steps), ("walk", natsJ w), ("holonomy", ratJ h),
              ("representative", .arr (D.comparisons.map fun c => .arr [natJ c.i, natJ c.j, ratJ c.value])),
              ("cover_ref", (p.get? "cover_ref").getD .null),
              ("does_not_establish", .str "that no gluing exists over any refinement of the cover, or anything about the base"),
              ("earliest_failed_gate", .str "effectivity"), ("structural_level", .str "underlying-object")])]))
      | .undetermined r =>
        if bool p "request_global" then
          reject "F-DSC-GLOBAL-WITHOUT-EFFECTIVITY" "datum" s!"effectivity is open ({r}); no global object is returned"
        else value (.obj (base ++ [("effectivity", .str "Open"), ("reason", .str r)]))

def sectionDescent (p : Json) : Json :=
  if bool p "object_certificate" then
    reject "F-SIT-SECTION-AS-OBJECT" "object_certificate"
      "a section-level gluing receipt is not an object-level descent certificate"
  else withSite p fun S =>
    let X := Site.presheafOf (sub p "presheaf")
    ofR "family" (Descent.certifySections S X (nat p "object") (Site.natList ((p.get? "sieve").getD .null))
        (Site.natList ((p.get? "family").getD .null))) fun
      | .receipt s => value (.obj [("kind", .str "SectionDescentReceipt"), ("global_section", natJ s),
          ("object_descent_certified", .bool false)])
      | .noAmalgamation => value (.obj [("kind", .str "Obstruction"), ("reason", .str "no amalgamation")])
      | .nonUnique ss => value (.obj [("kind", .str "Obstruction"), ("reason", .str "non-unique amalgamation"),
          ("amalgamations", natsJ ss)])

def nerve (p : Json) : Json := withSite p fun S =>
  let cover := (Site.arrOf ((p.get? "cover").getD .null)).filterMap Site.pairOf
  ofR "cover" (Descent.nerve S (nat p "object") cover (nat p "degree") (bool p "dedupe")) fun N =>
    value (.obj [("augmentation", natJ N.augmentation), ("truncation", natJ (nat p "degree")),
      ("degrees", .arr (N.degrees.map fun (k, cs) => .obj [("degree", natJ k), ("components", natJ cs.length),
        ("ledger", .arr (cs.map fun (t, o) => .obj [("indices", natsJ t), ("object", natJ o)]))])),
      ("duplicates", .arr (N.duplicates.map fun (a, b) => .arr [natJ a, natJ b])),
      ("ledger_category", .str "Fam_f(C)")])

def cochainOf (j : Json) : List (List Nat × Int) :=
  (Site.arrOf j).filterMap fun e =>
    match e with
    | .arr [t, .int v] => some (Site.natList t, v)
    | _ => none

def cocycle (p : Json) : Json := withSite p fun S =>
  let co := sub p "coefficients"
  let A : Descent.Cyclic := ⟨(Site.arrOf ((co.get? "modulus").getD .null)).filterMap Site.pairOf,
    (Site.arrOf ((co.get? "mult").getD .null)).filterMap fun e =>
      match Site.natList e with
      | [u, v, r] => some ((u, v), r)
      | _ => none⟩
  let prim := (p.get? "primitive").map cochainOf
  ofR "cochain" (Descent.checkCocycle S A (Site.natList ((p.get? "cover").getD .null)) (nat p "degree")
      (cochainOf ((p.get? "cochain").getD .null)) prim (let a := strs p "asks"; if a.isEmpty then ["cocycle"] else a)) fun
    | .cocycle => value (.obj [("verdict", .str "Cocycle"), ("receipt", .str "computation")])
    | .suppliedCoboundary => value (.obj [("verdict", .str "SuppliedCoboundary")])
    | .nonzeroDifferential t v => value (.obj [("verdict", .str "NonzeroDifferential"), ("at", natsJ t), ("value", .int v)])
    | .residual t v => value (.obj [("verdict", .str "PrimitiveResidual"), ("at", natsJ t), ("value", .int v)])

def propertyDescent (p : Json) : Json :=
  let r := sub p "record"
  ofR "topology" (Descent.applyPropertyDescent ⟨(r.getStr? "property").getD "", (r.getStr? "topology").getD "",
      (r.getStr? "descends").getD "", Check.strList r "hypotheses"⟩ (str p "property") (str p "topology"))
    fun _ => success

def obstructionReport (p : Json) : Json :=
  ofR "report" (Descent.judgeObstructionReport (str p "earliest_failed_gate") (str p "label") (str p "structural_level"))
    fun _ => success

def hypercover (p : Json) : Json :=
  ofR "claim" (Descent.hypercoverObligations (nat p "degree") (p.getStr? "claim")) fun (obs, res) =>
    value (.obj [("obligations", .arr (obs.map .str)), ("open_residual", .str res), ("status", .str "O")])

def refinement (p : Json) : Json := ofR "reading" (Descent.refinementReport (str p "reading")) fun _ => success

/-! ## Part VII: the contract register -/

def contractJ (c : Contracts.Contract) : Json :=
  .obj [("id", .str c.id), ("title", .str c.title), ("class", .str c.cls.code), ("binding", .str c.binding),
    ("termination", .str c.term),
    ("implementation", match c.implementedBy with
      | some j => .obj [("status", .str "implemented"), ("judgment", .str j)]
      | none => .obj [("status", .str "absent"), ("declared", .bool true)])]

def contract (p : Json) : Json :=
  match Contracts.find? (str p "id") with
  | some c => value (contractJ c)
  | none => reject "F-ALG-COMPONENT-ABSENT" "id" s!"{str p "id"} is not a contract of the frozen catalogue"

def contractClass (p : Json) : Json :=
  ofR "class" (Contracts.changeClass (str p "id") (str p "via") (str p "requested")) fun _ => success

def registryAct (p : Json) : Json :=
  ofR "act" (Contracts.registryAct (str p "act")) fun _ =>
    value (.obj [("contracts", natJ Contracts.register.length),
      ("unimplemented", .arr (Contracts.unimplemented.map fun c => .obj [("id", .str c.id), ("class", .str c.cls.code),
        ("binding", .str c.binding)]))])

def conformance (p : Json) : Json :=
  let claims := ((p.getArr? "claims").getD []).filterMap fun e => do
    pure ((← e.getStr? "id"), (← e.getStr? "status"))
  ofR "claims" (Contracts.judgeConformance claims) fun _ => success

def contractEnvelope (p : Json) : Json :=
  match Contracts.judgeEnvelope (sub p) with
  | .ok () => success
  | .error e => reject e.code e.field e.detail

def presheaf (p : Json) : Json :=
  let P := Site.posetOf (sub p "poset")
  ofR "presheaf" (Site.readAtoms ((p.getStr? "reading").getD "table") >>= fun _ => Site.validatePoset P >>= fun _ =>
      Site.validatePresheaf P (Site.presheafOf (sub p "presheaf")))
    fun _ => value (.obj [("verified", .arr [.str "typed", .str "variance", .str "total", .str "identity",
      .str "composition"]), ("reading", .str "a table of opaque atoms")])

def route (p : Json) : Json :=
  match str p "judgment" with
  | "licence" => licenceWith ⟨[], fun _ => .obj [("tag", .str "Rejection")], []⟩ p
  | "record" => record p
  | "sha512" => value (.str (Hex.encode (Sha512.hash (hexBytes (str p "message")))))
  | "ed25519_verify" =>
    value (.bool (Ed25519.verify (hexBytes (str p "key")) (hexBytes (str p "message")) (hexBytes (str p "signature"))))
  | "finite_category" => finiteCategory p
  | "pullback" => pullback p
  | "commuting" => commuting p
  | "reindex" => reindex p
  | "poset" => poset p
  | "site" => site p
  | "sheaf" => sheaf p
  | "sheafify" => sheafify p
  | "collapse" => collapse p
  | "descent" => descent p
  | "section_descent" => sectionDescent p
  | "nerve" => nerve p
  | "cocycle" => cocycle p
  | "property_descent" => propertyDescent p
  | "obstruction_report" => obstructionReport p
  | "hypercover" => hypercover p
  | "refinement" => refinement p
  | "contract" => contract p
  | "contract_class" => contractClass p
  | "registry" => registryAct p
  | "conformance" => conformance p
  | "contract_envelope" => contractEnvelope p
  | "presheaf" => presheaf p
  | _ => ((((JudgeTopos.route? p).orElse fun _ => JudgeDiscovery.route? p).orElse fun _ => JudgeLayers.route? p).orElse
      fun _ => JudgeLinear.route? p) |>.orElse (fun _ => JudgeAttack.route? p) |>.orElse (fun _ => JudgeDiscover.route? p) |>.orElse (fun _ => JudgeDcy.route? p) |>.orElse (fun _ => JudgeCjg.route? p) |>.orElse (fun _ => JudgePromote.route? p) |>.orElse (fun _ => JudgeRmd.route? p)
      |>.orElse (fun _ => JudgeEvolution.route? p) |>.orElse (fun _ => JudgeAha.route? p)
      |>.orElse (fun _ => JudgeLadder.route? p) |>.getD
      (Judge.route p)

/-- The names the router accepts, for `info`. -/
def judgments : List String := Judge.judgments ++ ["licence", "record", "sha512", "ed25519_verify", "finite_category", "pullback", "commuting",
  "reindex", "poset", "site", "sheaf", "sheafify", "collapse", "descent", "section_descent", "nerve", "cocycle",
  "property_descent", "obstruction_report", "hypercover", "refinement", "contract", "contract_class", "registry",
  "conformance", "contract_envelope", "presheaf"] ++ JudgeTopos.judgments ++ JudgeDiscovery.judgments ++ JudgeLayers.judgments ++
  JudgeLinear.judgments ++ JudgeAttack.judgments ++ JudgeDiscover.judgments ++ JudgeDcy.judgments ++ JudgeCjg.judgments ++ JudgePromote.judgments ++
  JudgeRmd.judgments ++ JudgeEvolution.judgments ++ JudgeAha.judgments ++
  JudgeLadder.judgments

end GaiMua.JudgeMath
