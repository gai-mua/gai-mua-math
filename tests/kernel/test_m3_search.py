"""M3-7: the sixteen bounded and heuristic contracts whose substrate M3 supplied (search in R2, checked in R1).

Each test runs the contract's search, checks that only checker-accepted candidates are returned (proposals supplied
from outside are listed when rejected), and exercises the negative control: the prohibited conclusion of the frozen
ledger is refused with the code of the contract's failure family.
"""

from __future__ import annotations

from typing import Any

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean


def ok(o: outcome.Outcome) -> Any:
    assert isinstance(o, outcome.Success), o
    return o.value


def refused(o: outcome.Outcome, code: str) -> outcome.Rejection:
    assert isinstance(o, outcome.Rejection), o
    assert o.code == code, o
    return o


def cands(v: dict[str, Any], contract: str) -> list[dict[str, Any]]:
    assert v["contract"] == contract
    assert v["class"] == "ALG-H"
    assert v["status"] == "R"
    assert v["search_trace"]
    return [c["candidate"] for c in v["candidates"]]


def bounded(v: dict[str, Any], contract: str) -> Any:
    assert v["contract"] == contract
    assert v["class"] == "ALG-B"
    assert v["non_promotion_ceiling"] == "R"
    assert v["bound"] > 0
    return v["value"]


def r(a: int, b: int = 1) -> list[int]:
    return [a, b]


# ---------------------------------------------------------------------------------------------------- ALG-062
@pytest.mark.requirement("GM-ALG-083")
def test_alg_062(kernel: KernelProcess) -> None:
    def untilt(element: list[dict[str, Any]], **kw: Any) -> outcome.Outcome:
        kw.setdefault("precision", 2)
        kw.setdefault("input_precision", 2)
        return kernel.judge("tilt_untilt", p=2, direction="untilt", element=element, **kw)

    v = bounded(ok(untilt([{"e": r(1, 2), "c": 1}])), "ALG-062")
    assert v["sharp"] == [{"e": r(1, 2), "c": 1}]
    assert v["lift_independent"] is True
    # (1 + t^(1/2))^# = (1 + p^(1/4))^2 = 1 + 2 p^(1/4) + p^(1/2) modulo 4: the untilt is not additive
    v = bounded(ok(untilt([{"e": r(0), "c": 1}, {"e": r(1, 2), "c": 1}])), "ALG-062")
    assert v["sharp"] == [{"e": r(0), "c": 1}, {"e": r(1, 4), "c": 2}, {"e": r(1, 2), "c": 1}]
    # the tilt of that element modulo p is 1 + t^(1/2)
    v = bounded(ok(kernel.judge("tilt_untilt", p=2, direction="tilt", precision=1, element=v["sharp"])), "ALG-062")
    assert v["tilt_mod_t"] == [{"e": r(0), "c": 1}, {"e": r(1, 2), "c": 1}]
    # multiplicativity is checked on a supplied pair
    v = bounded(ok(untilt([{"e": r(1, 2), "c": 1}], multiplicative_with=[[{"e": r(1, 4), "c": 1}]])), "ALG-062")
    assert v["multiplicative_checks"] == [True]
    # modulo 8 needs the input modulo t^4
    refused(untilt([{"e": r(1, 2), "c": 1}], precision=3), "F-HAP-PRECISION-ABSENT")
    refused(kernel.judge("tilt_untilt", p=2, direction="tilt", precision=2, element=[]), "F-HAP-PRECISION-ABSENT")
    refused(untilt([{"e": r(1, 2), "c": 1}], claim="ExactInverse"), "F-HAP-PRECISION-ABSENT")


# ---------------------------------------------------------------------------------------------------- ALG-074
def table(n: int, mul: Any) -> dict[str, Any]:
    return {"n": n, "identity": 0, "table": [[mul(a, b) for b in range(n)] for a in range(n)]}


def tri(x: int) -> tuple[int, int, int]:
    return x // 9, (x // 3) % 3, x % 3


def heisenberg(x: int, y: int) -> int:
    (a, b, c), (d, e, f) = tri(x), tri(y)
    return 9 * ((a + d) % 3) + 3 * ((b + e) % 3) + (c + f + a * e) % 3


def elementary(x: int, y: int) -> int:
    (a, b, c), (d, e, f) = tri(x), tri(y)
    return 9 * ((a + d) % 3) + 3 * ((b + e) % 3) + (c + f) % 3


FAMILY = [
    {"name": "C3^3", "group": table(27, elementary)},
    {"name": "Heis(3)", "group": table(27, heisenberg)},
    {"name": "C27", "group": table(27, lambda a, b: (a + b) % 27)},
    {"name": "C9xC3", "group": table(27, lambda a, b: 3 * ((a // 3 + b // 3) % 9) + (a + b) % 3)},
]


@pytest.mark.requirement("GM-ALG-074", "GM-ALG-095")
def test_alg_074(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("reconstruction_counterexample", invariant="order_statistics", family=FAMILY, budget=10))
    found = cands(v, "ALG-074")
    # (Z/3)^3 and the Heisenberg group of order 27: every non-identity element has order 3, one is abelian
    assert [(c["left"], c["right"]) for c in found] == [("C3^3", "Heis(3)")]
    assert found[0]["distinguished_by"] == "abelian"
    # by order alone, the Heisenberg group collides with each abelian group
    v = ok(kernel.judge("reconstruction_counterexample", invariant="order", family=FAMILY, budget=10))
    assert len(cands(v, "ALG-074")) == 3
    # a budget that stops before the colliding pair finds nothing, and that is not reconstruction
    v = ok(kernel.judge("reconstruction_counterexample", invariant="order_statistics", family=FAMILY[1:], budget=10))
    assert v["result"] == "NoCandidate"
    refused(
        kernel.judge(
            "reconstruction_counterexample",
            invariant="order_statistics",
            family=FAMILY[1:],
            budget=10,
            claim="Reconstructs",
        ),
        "F-HAP-SEARCH-AS-ABSENCE",
    )


# ---------------------------------------------------------------------------------------------------- ALG-124
ATLAS = {
    "points": 4,
    "charts": [[0, 1], [2, 3]],
    "relation": [[0, 0], [1, 1], [2, 2], [3, 3], [0, 1], [1, 0], [2, 3], [3, 2]],
    "topology": "v",
}


@pytest.mark.requirement("GM-ALG-133", "GM-ALG-123")
def test_alg_124(kernel: KernelProcess) -> None:
    v = bounded(ok(kernel.judge("v_atlas", atlas=ATLAS, bound=10)), "ALG-124")
    assert v["quotient_classes"] == [[0, 1], [2, 3]]
    assert len(v["obligations"]) == 3
    refused(kernel.judge("v_atlas", atlas=ATLAS | {"topology": "proetale"}, bound=10), "F-DER-LABELS-INTERCHANGED")
    refused(
        kernel.judge("v_atlas", atlas=ATLAS | {"charts": [[0, 1], [2]]}, bound=10), "F-DER-BOUNDED-AS-REPRESENTABLE"
    )
    nontransitive = ATLAS | {"relation": [*ATLAS["relation"], [1, 2], [2, 1]]}
    refused(kernel.judge("v_atlas", atlas=nontransitive, bound=10), "F-DER-BOUNDED-AS-REPRESENTABLE")
    refused(kernel.judge("v_atlas", atlas=ATLAS, bound=3), "F-DER-BOUNDED-AS-REPRESENTABLE")
    refused(kernel.judge("v_atlas", atlas=ATLAS, bound=10, claim="Diamond"), "F-DER-BOUNDED-AS-REPRESENTABLE")


# ---------------------------------------------------------------------------------------- ALG-082, 083, 086, 087, 094
RULES = [
    {"body": [], "head": 1},
    {"body": [1], "head": 2},
    {"body": [3], "head": 4},
    {"body": [3], "head": 5},
    {"body": [4, 5], "head": 6},
]
WORLD = {"rules": RULES, "constraints": [], "vocabulary": [1, 2, 3, 4, 5, 6]}


@pytest.mark.requirement("GM-ALG-095")
def test_alg_082(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("deficit_classifier", world=WORLD, obligations=[2, 3, 6], budget=10, proposed=[2]))
    found = cands(v, "ALG-082")
    assert [(c["deficit"], c["blocks_rules"]) for c in found] == [(3, 2), (6, 0)]
    assert v["rejected_proposals"] == [2]
    refused(
        kernel.judge("deficit_classifier", world=WORLD, obligations=[3], budget=10, claim="AuthoriseWorld"),
        "F-ENG-DEFICIT-AUTHORISES",
    )


@pytest.mark.requirement("GM-ALG-095")
def test_alg_083(kernel: KernelProcess) -> None:
    corpus = [
        {
            "id": "V1-FC-003",
            "handles": ["expressivity"],
            "requires": [1],
            "source": "[S01, p. 1]",
            "basis": "approved_corpus",
        },
        {"id": "V1-FC-099", "handles": ["expressivity"], "requires": [], "source": "x", "basis": "approved_corpus"},
        {"id": "V2-MT-002", "handles": ["expressivity"], "requires": [3], "source": "y", "basis": "approved_corpus"},
        {"id": "V1-FC-004", "handles": ["expressivity"], "requires": [], "source": "z", "basis": "cooccurrence"},
    ]
    v = ok(kernel.judge("operator_retriever", world=WORLD, deficit_kind="expressivity", corpus=corpus, budget=10))
    assert [c["operator"] for c in cands(v, "ALG-083")] == ["V1-FC-003"]
    assert [x["id"] for x in v["rejected"]] == ["V1-FC-099", "V2-MT-002", "V1-FC-004"]
    assert v["rejected"][2]["reason"] == "F-ENG-COOCCURRENCE-AS-OPERATOR"
    refused(
        kernel.judge(
            "operator_retriever",
            world=WORLD,
            deficit_kind="expressivity",
            corpus=corpus,
            budget=10,
            claim="ApplicableTheorem",
        ),
        "F-ENG-OPERATOR-AS-THEOREM",
    )


@pytest.mark.requirement("GM-ALG-095")
def test_alg_086(kernel: KernelProcess) -> None:
    worlds = [
        {"id": "w1", "rules": RULES[:2], "cost": 2},
        {"id": "w2", "rules": [{"body": [], "head": 2}], "cost": 1},
        {"id": "w3", "rules": RULES[:1], "cost": 0},
    ]
    v = ok(kernel.judge("world_router", goal=2, worlds=worlds, budget=10))
    assert [c["world"] for c in cands(v, "ALG-086")] == ["w2", "w1"]
    refused(
        kernel.judge("world_router", goal=2, worlds=worlds, budget=10, claim="WorldCorrect"),
        "F-ENG-SCORE-AS-CORRECTNESS",
    )


@pytest.mark.requirement("GM-ALG-095")
def test_alg_087(kernel: KernelProcess) -> None:
    v = bounded(ok(kernel.judge("bounded_materializer", rules=RULES, bound=3, focus=[2, 6])), "ALG-087")
    assert v["fragment"] == [{"atom": 1, "rule": 0}, {"atom": 2, "rule": 1}]
    v = ok(kernel.judge("bounded_materializer", rules=RULES, bound=1, focus=[2, 6]))
    assert v["residual"]["not_materialised"] == [2, 6]
    for claim in ("World", "Underivable"):
        refused(kernel.judge("bounded_materializer", rules=RULES, bound=1, claim=claim), "F-ENG-FRAGMENT-AS-WORLD")


@pytest.mark.requirement("GM-ALG-108")
def test_alg_094(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("adjudicator", proposal=RULES[:2], result=RULES[:1], experiments=[1, 2, 3], budget=10))
    found = cands(v, "ALG-094")
    assert [(c["experiment"], c["proposal_predicts"], c["result_predicts"]) for c in found] == [(2, True, False)]
    refused(
        kernel.judge("adjudicator", proposal=RULES[:2], result=RULES[:1], experiments=[2], budget=10, claim="Promote"),
        "F-ENG-DEBATE-PROMOTES",
    )


# ---------------------------------------------------------------------------------------------- ALG-092, 093
TOKENS = {
    "d1": ["let", "f", "compose", "g", "h"],
    "d2": ["map", "A", "B", "map", "B", "D", "map", "A", "C", "map", "C", "D"],
}
CORPUS = [{"id": d, "tokens": t} for d, t in TOKENS.items()]


@pytest.mark.requirement("GM-ALG-106")
def test_alg_092(kernel: KernelProcess) -> None:
    ops = [{"name": "compose", "arity": 2}]
    proposed = [
        {"doc": "d1", "offset": 2, "op": "compose", "args": ["g", "h"], "basis": "extraction_grammar"},
        {"doc": "d1", "offset": 1, "op": "compose", "args": ["g", "h"], "basis": "extraction_grammar"},
        {"doc": "d1", "offset": 1, "op": "compose", "args": ["f", "g"], "basis": "cooccurrence"},
    ]
    v = ok(kernel.judge("event_extractor", corpus=CORPUS, operators=ops, budget=10, proposed=proposed))
    found = cands(v, "ALG-092")
    assert found[0] == {"doc": "d1", "offset": 2, "op": "compose", "args": ["g", "h"]}
    assert len(v["rejected_proposals"]) == 2
    refused(
        kernel.judge("event_extractor", corpus=CORPUS, operators=ops, budget=10, claim="Operator"),
        "F-ENG-COOCCURRENCE-AS-OPERATOR",
    )


@pytest.mark.requirement("GM-ALG-107", "GM-ALG-095")
def test_alg_093(kernel: KernelProcess) -> None:
    ops = [{"name": "map", "arity": 2}]
    events = [
        {"doc": "d2", "offset": i, "op": "map", "args": TOKENS["d2"][i + 1 : i + 3], "basis": "extraction_grammar"}
        for i in (0, 3, 6, 9)
    ]
    v = ok(kernel.judge("cognitive_graph", corpus=CORPUS, operators=ops, events=events, budget=10))
    assert len(v["edges"]) == 4
    assert all(e["attribution"].startswith("d2@") for e in v["edges"])
    squares = [c["square"] for c in cands(v, "ALG-093")]
    assert ["A", "B", "C", "D"] in squares
    refused(
        kernel.judge("cognitive_graph", corpus=CORPUS, operators=ops, events=events, budget=10, claim="Commutes"),
        "F-ENG-SHAPE-AS-COMMUTATIVITY",
    )


# ---------------------------------------------------------------------------------------------- ALG-096, 097, 098
@pytest.mark.requirement("GM-ALG-109")
def test_alg_096(kernel: KernelProcess) -> None:
    motifs = [
        {"motif": ["for", "all"], "spans": [{"document": "d1", "offset": 0}]},
        {"motif": ["exists", "y"], "spans": [{"document": "d1", "offset": 3}, {"document": "d2", "offset": 0}]},
        {"motif": ["such", "that"], "spans": []},
    ]
    v = ok(kernel.judge("lexicon_former", motifs=motifs, existing=["for_all"], budget=10))
    found = cands(v, "ALG-096")
    assert [c["lexeme"] for c in found] == ["exists_y"]
    assert found[0]["denotation"].startswith("unassigned")
    refused(
        kernel.judge("lexicon_former", motifs=motifs, existing=[], budget=10, claim="CreatesSemantics"),
        "F-LNG-NAME-AS-SEMANTICS",
    )


def app(op: str, lhs: Any, rhs: Any) -> dict[str, Any]:
    return {"op": op, "lhs": lhs, "rhs": rhs}


A, B, C = {"atom": "a"}, {"atom": "b"}, {"atom": "c"}
# (a+b)*c, a+(b*c), c+(a*b), (a+b)+c: the conventional table (* above +, + to the left) needs one pair of parentheses,
# every other table at least two
TREES = [
    app("*", app("+", A, B), C),
    app("+", A, app("*", B, C)),
    app("+", C, app("*", A, B)),
    app("+", app("+", A, B), C),
]


@pytest.mark.requirement("GM-ALG-109")
def test_alg_097(kernel: KernelProcess) -> None:
    v = ok(kernel.judge("notation_forge", operators=["+", "*"], levels=[1, 2], corpus=TREES, budget=50))
    best = cands(v, "ALG-097")[0]
    assert best["parentheses"] == 1
    for c in cands(v, "ALG-097"):
        t = {o["op"]: o for o in c["table"]}
        assert c["parentheses"] > 1 or (t["*"]["precedence"] > t["+"]["precedence"] and t["+"]["assoc"] == "left")
    refused(
        kernel.judge("notation_forge", operators=["+"], levels=[1], corpus=TREES, budget=5, claim="AltersMeaning"),
        "F-LNG-NOTATION-ALTERS",
    )


def con(name: str, *args: Any) -> dict[str, Any]:
    return {"con": name, "args": [{"binders": [], "body": a} for a in args]}


@pytest.mark.requirement("GM-ALG-109")
def test_alg_098(kernel: KernelProcess) -> None:
    lexemes = [
        {"name": "zero", "arg_sorts": [], "result": "Nat"},
        {"name": "succ", "arg_sorts": ["Nat"], "result": "Nat"},
        {"name": "plus", "arg_sorts": ["Nat", "Nat"], "result": "Nat"},
        {"name": "tt", "arg_sorts": [], "result": "Bool"},
    ]
    examples = [
        {"term": con("succ", con("zero")), "sort": "Nat"},
        {"term": con("plus", con("zero"), con("succ", con("zero"))), "sort": "Nat"},
    ]
    v = ok(kernel.judge("grammar_synthesizer", version="g1", lexemes=lexemes, examples=examples, budget=10))
    best = cands(v, "ALG-098")[0]
    assert [c["name"] for c in best["constructors"]] == ["zero", "succ", "plus"]
    assert best["status"].startswith("ungrounded")
    refused(
        kernel.judge(
            "grammar_synthesizer", version="g1", lexemes=lexemes, examples=examples, budget=10, claim="ApplyRule"
        ),
        "F-LNG-RULE-UNGROUNDED",
    )


# ---------------------------------------------------------------------------------------------- ALG-105, 106, 107
@pytest.mark.requirement("GM-ALG-109")
def test_alg_105(kernel: KernelProcess) -> None:
    patches = [
        {"id": "A", "points": [0, 1, 2]},
        {"id": "B", "points": [2, 3]},
        {"id": "C", "points": [3, 4]},
        {"id": "D", "points": [0, 1, 2, 3, 4]},
    ]
    v = ok(kernel.judge("cover_planner", region=[0, 1, 2, 3, 4], patches=patches, budget=64))
    found = cands(v, "ALG-105")
    assert found[0]["patches"] == ["D"]
    assert ["A", "C"] in [c["patches"] for c in found]
    assert found[0]["reading"] == "a task partition"
    region = [0, 1, 2, 3, 4]
    refused(
        kernel.judge("cover_planner", region=region, patches=patches, budget=16, claim="Cover"),
        "F-LNG-PARTITION-AS-COVER",
    )
    v = ok(
        kernel.judge("cover_planner", region=region, patches=patches, budget=16, claim="Cover", site_contract="site:1")
    )
    assert cands(v, "ALG-105")[0]["site_contract"] == "site:1"


@pytest.mark.requirement("GM-ALG-119", "GM-ALG-109")
def test_alg_106(kernel: KernelProcess) -> None:
    sections = [{"patch": "A", "values": [[1, 5], [2, 0]]}, {"patch": "B", "values": [[2, 1], [3, 0]]}]
    v = ok(kernel.judge("obstruction_analyzer", sections=sections, family_size=2, budget=10))
    assert v["obstructions"] == [["A", "B", 2]]
    kinds = [c["kind"] for c in cands(v, "ALG-106")]
    assert kinds == ["repair", "universe_shift"]
    assert all(c["retains_obstruction_record"] for c in cands(v, "ALG-106"))
    refused(
        kernel.judge("obstruction_analyzer", sections=sections, family_size=3, budget=10), "F-LNG-SECTIONS-SELECTED"
    )
    refused(
        kernel.judge("obstruction_analyzer", sections=sections, family_size=2, budget=10, claim="ShiftErases"),
        "F-LNG-SHIFT-ERASES",
    )


@pytest.mark.requirement("GM-ALG-120")
def test_alg_107(kernel: KernelProcess) -> None:
    patches = [{"id": "A", "points": [0, 1, 2]}, {"id": "B", "points": [2, 3]}, {"id": "C", "points": [2, 4]}]
    v = ok(kernel.judge("descent_planner", patches=patches, budget=10))
    dag = cands(v, "ALG-107")[0]["dag"]
    ids = [n["id"] for n in dag]
    assert {"pair:A:B", "pair:A:C", "pair:B:C", "triple:A:B:C", "glue"} <= set(ids)
    missing = [n for n in dag if n["id"] != "triple:A:B:C"]
    assert (
        ok(kernel.judge("descent_planner", patches=patches, budget=10, proposed=missing))["proposal_accepted"] is False
    )
    for claim, code in (("DescentCertificate", "F-LNG-PLAN-AS-CERTIFICATE"), ("Proved", "F-LNG-BUNDLE-AS-PROOF")):
        refused(kernel.judge("descent_planner", patches=patches, budget=10, claim=claim), code)


@pytest.mark.requirement("GM-ALG-109", "GM-ALG-120")
def test_checker_isolated(kernel: KernelProcess) -> None:
    # a confusable lexeme (Cyrillic U+0430 for Latin a) is not returned; an unlinked one is not either
    motifs = [{"motif": ["\u0430ll"], "spans": [{"document": "d1", "offset": 0}]}, {"motif": ["b"], "spans": []}]
    v = ok(kernel.judge("lexicon_former", motifs=motifs, existing=["all"], budget=10))
    assert v["result"] == "NoCandidate"
    # a proposed plan that is a DAG but leaves a required face unscheduled is not accepted
    patches = [{"id": "A", "points": [0, 1, 2]}, {"id": "B", "points": [2, 3]}, {"id": "C", "points": [2, 4]}]
    dag = cands(ok(kernel.judge("descent_planner", patches=patches, budget=10)), "ALG-107")[0]["dag"]
    pruned = [n if n["id"] != "glue" else n | {"deps": [d for d in n["deps"] if d != "triple:A:B:C"]} for n in dag]
    pruned = [n for n in pruned if n["id"] != "triple:A:B:C"]
    assert (
        ok(kernel.judge("descent_planner", patches=patches, budget=10, proposed=pruned))["proposal_accepted"] is False
    )
    assert ok(kernel.judge("descent_planner", patches=patches, budget=10, proposed=dag))["proposal_accepted"] is True
