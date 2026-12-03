"""M3-3, Chapter 49: notation (T-NOT-001 to T-NOT-022).

The profile here is an operator table: `+` left-associative at 1, `*` left at 2, `^` right at 3, `=` non-associative
at 0. Ring R1 parses with precedence climbing and prints with the parentheses the table requires; ring R2 parses
independently with the shunting-yard algorithm; the tree is returned only when the two agree.
"""

from __future__ import annotations

from typing import Any

import pytest

from gaimua import outcome
from gaimua.kernel_client import KernelProcess

pytestmark = pytest.mark.lean

PROFILE = [
    {"op": "+", "precedence": 1, "assoc": "left"},
    {"op": "*", "precedence": 2, "assoc": "left"},
    {"op": "^", "precedence": 3, "assoc": "right"},
    {"op": "=", "precedence": 0, "assoc": "none"},
]


def ok(o: outcome.Outcome) -> Any:
    assert isinstance(o, outcome.Success), o
    return o.value


def refused(o: outcome.Outcome, code: str) -> outcome.Rejection:
    assert isinstance(o, outcome.Rejection), o
    assert o.code == code, o
    return o


def toks(s: str) -> list[dict[str, str]]:
    out: list[dict[str, str]] = []
    for ch in s.replace(" ", ""):
        if ch in "()":
            out.append({"paren": ch})
        elif ch in "+*^=":
            out.append({"op": ch})
        else:
            out.append({"ident": ch})
    return out


def atom(x: str) -> dict[str, Any]:
    return {"atom": x}


def app(op: str, lhs: dict[str, Any], rhs: dict[str, Any]) -> dict[str, Any]:
    return {"op": op, "lhs": lhs, "rhs": rhs}


@pytest.mark.requirement("GM-GML-048")
def test_t_not_001(kernel: KernelProcess) -> None:
    refused(kernel.judge("not_authoritative", representation="surface-string"), "F-NOT-SURFACE-AUTHORITATIVE")
    v = ok(kernel.judge("not_parse", profile=PROFILE, tokens=toks("a + b * c")))
    assert v["tree"] == app("+", atom("a"), app("*", atom("b"), atom("c")))


@pytest.mark.requirement("GM-GML-049")
def test_t_not_002(kernel: KernelProcess) -> None:
    # a second parser that reads `a + b * c` left to right disagrees; neither wins
    wrong = app("*", app("+", atom("a"), atom("b")), atom("c"))
    refused(
        kernel.judge("not_parse", profile=PROFILE, tokens=toks("a + b * c"), second_tree=wrong),
        "F-NOT-PARSER-DIVERGENCE",
    )
    # both parsers refuse a chained non-associative operator
    refused(kernel.judge("not_parse", profile=PROFILE, tokens=toks("a = b = c")), "F-NOT-PARSER-DIVERGENCE")
    for s in ("a ^ b ^ c", "(a + b) * c", "a * b + c * d", "a = b + c"):
        ok(kernel.judge("not_parse", profile=PROFILE, tokens=toks(s)))


@pytest.mark.requirement("GM-GML-050")
def test_t_not_003(kernel: KernelProcess) -> None:
    for x in ("import", "inference-rule", "macro-authority", "activation"):
        refused(kernel.judge("not_raw_text", introduces=x), "F-NOT-TEXT-INJECTION")


ENV = [{"key": k, "value": f"{k}:1"} for k in ("world", "language", "context", "binders", "profile")]


@pytest.mark.requirement("GM-GML-051")
def test_t_not_004(kernel: KernelProcess) -> None:
    refused(kernel.judge("not_environment", environment=ENV, basis="declaration"), "F-NOT-UNDECLARED-ENVIRONMENT")
    full = [*ENV, {"key": "ambiguity_budget", "value": "1"}]
    ok(kernel.judge("not_environment", environment=full, basis="declaration"))
    refused(kernel.judge("not_environment", environment=full, basis="producible"), "F-NOT-UNDECLARED-ENVIRONMENT")


ITEMS = [
    "world-compatibility",
    "language-compatibility",
    "lexical-forms",
    "token-boundaries",
    "whitespace",
    "precedence",
    "associativity",
    "grouping",
    "fixities",
    "layout",
    "qualified-names",
    "binder-syntax",
    "implicit-arguments",
    "overload-policy",
    "unprinted-coercions",
    "unicode-policy",
    "confusable-policy",
    "accessibility",
    "fidelity-class",
    "ambiguity-budget",
]


@pytest.mark.requirement("GM-GML-052")
def test_t_not_005(kernel: KernelProcess) -> None:
    args = {"label": "archival-explicit", "items": ITEMS, "recovery_target": "exact-syntax"}
    refused(kernel.judge("not_profile", **args, layers=2), "F-NOT-SILENT-LAYERING")
    ok(kernel.judge("not_profile", **args, layers=2, resolution="domain-over-general"))
    refused(kernel.judge("not_profile", **{**args, "items": ITEMS[:19]}, layers=1), "F-NOT-SILENT-LAYERING")


@pytest.mark.requirement("GM-GML-053")
def test_t_not_006(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("not_identify", basis="glyph-familiarity", target="exact-syntax", claim="structure"),
        "F-NOT-PROFILE-GUESSED",
    )
    refused(
        kernel.judge("not_identify", basis="label", target="normalised-tree", claim="exact-source"),
        "F-NOT-RECOVERY-OVERPROMISED",
    )


@pytest.mark.requirement("GM-GML-054")
def test_t_not_007(kernel: KernelProcess) -> None:
    ok(kernel.judge("not_receive", carried="publication-compact", compatible=[], action="uninterpreted"))
    refused(
        kernel.judge("not_receive", carried="publication-compact", compatible=[], action="interpret"),
        "F-NOT-PROFILE-GUESSED",
    )
    refused(kernel.judge("not_receive", compatible=["archival-explicit"], action="interpret"), "F-NOT-PROFILE-GUESSED")


@pytest.mark.requirement("GM-GML-055")
def test_t_not_008(kernel: KernelProcess) -> None:
    refused(kernel.judge("not_contract", provided="alpha", claimed="token-exact"), "F-NOT-CONTRACT-SUBSTITUTED")
    ok(kernel.judge("not_contract", provided="syntax", claimed="syntax"))
    # the syntax round trip of the profile, checked by printing and reparsing
    for tree in (
        app("*", app("+", atom("a"), atom("b")), atom("c")),
        app("^", app("^", atom("a"), atom("b")), atom("c")),
        app("+", atom("a"), app("+", atom("b"), atom("c"))),
    ):
        v = ok(kernel.judge("not_print", profile=PROFILE, tree=tree))
        assert v["syntax_round_trip"] is True
        assert ok(kernel.judge("not_parse", profile=PROFILE, tokens=v["tokens"]))["tree"] == tree


@pytest.mark.requirement("GM-GML-056")
def test_t_not_009(kernel: KernelProcess) -> None:
    # reparsing canonicalises: (a) * b prints as a * b, so the original surface is not recovered from the tree
    v = ok(kernel.judge("not_parse", profile=PROFILE, tokens=toks("(a) * b")))
    assert ok(kernel.judge("not_print", profile=PROFILE, tree=v["tree"]))["tokens"] == toks("a * b")
    refused(kernel.judge("not_exact", source_retained=False, basis="reparse"), "F-NOT-RECOVERY-OVERPROMISED")
    ok(kernel.judge("not_exact", source_retained=True, basis="retained-source"))


@pytest.mark.requirement("GM-GML-057")
def test_t_not_010(kernel: KernelProcess) -> None:
    refused(kernel.judge("not_candidates", candidates=3, budget=1, returned="unique"), "F-NOT-AMBIGUITY-RESOLVED")
    ok(kernel.judge("not_candidates", candidates=3, budget=1, returned="denied"))
    ok(kernel.judge("not_candidates", candidates=2, budget=3, returned="candidate-set"))


@pytest.mark.requirement("GM-GML-058")
def test_t_not_011(kernel: KernelProcess) -> None:
    refused(
        kernel.judge(
            "not_frontier", frontier="normalised-tree", claimed_recoverable=["comments"], loss_recorded=["comments"]
        ),
        "F-NOT-FRONTIER-EXCEEDED",
    )
    refused(kernel.judge("not_frontier", claimed_recoverable=[], loss_recorded=[]), "F-NOT-FRONTIER-EXCEEDED")


def loss(cat: str, rec: str) -> dict[str, str]:
    return {
        "category": cat,
        "distinction": f"the {cat}",
        "reason": "compact profile",
        "condition": "context:W@1",
        "recovery": rec,
    }


COMPACT = [
    loss("namespace-qualification", "conditional"),
    loss("type-arguments", "conditional"),
    loss("coercions", "conditional"),
    loss("binder-renaming", "guaranteed"),
]


@pytest.mark.requirement("GM-GML-059")
def test_t_not_012(kernel: KernelProcess) -> None:
    omitted = ["namespace-qualification", "type-arguments", "coercions", "binder-renaming"]
    ok(kernel.judge("not_losses", omitted=omitted, record=COMPACT))
    refused(kernel.judge("not_losses", omitted=omitted, record=COMPACT[:3]), "F-NOT-LOSS-ABSENT")
    refused(
        kernel.judge("not_losses", omitted=omitted[:1], record=[{**COMPACT[0], "condition": ""}]), "F-NOT-LOSS-ABSENT"
    )


@pytest.mark.requirement("GM-GML-060")
def test_t_not_013(kernel: KernelProcess) -> None:
    speech = [*COMPACT, loss("layout", "unavailable")]
    ok(kernel.judge("not_compose", inherited=COMPACT, composed=speech))
    upgraded = [
        loss("namespace-qualification", "conditional"),
        loss("type-arguments", "conditional"),
        loss("coercions", "guaranteed"),
        loss("binder-renaming", "guaranteed"),
        loss("layout", "unavailable"),
    ]
    refused(kernel.judge("not_compose", inherited=COMPACT, composed=upgraded), "F-NOT-LOSS-UPGRADED")
    refused(kernel.judge("not_compose", inherited=COMPACT, composed=COMPACT[1:]), "F-NOT-LOSS-UPGRADED")


@pytest.mark.requirement("GM-GML-061")
def test_t_not_014(kernel: KernelProcess) -> None:
    record = [loss("unresolved-alternatives", "conditional")]
    refused(kernel.judge("not_claim", claim="unique-elaboration", record=record), "F-NOT-FIDELITY-CLAIMED")
    refused(kernel.judge("not_claim", claim="exact-fidelity", record=COMPACT), "F-NOT-FIDELITY-CLAIMED")
    ok(kernel.judge("not_claim", claim="unique-elaboration", record=COMPACT))


@pytest.mark.requirement("GM-GML-062")
def test_t_not_015(kernel: KernelProcess) -> None:
    refused(
        kernel.judge("not_normalise", declared=False, recorded=True, purpose="display"),
        "F-NOT-NORMALIZATION-UNDECLARED",
    )
    refused(
        kernel.judge("not_normalise", declared=True, recorded=True, purpose="repair"), "F-NOT-NORMALIZATION-UNDECLARED"
    )
    ok(kernel.judge("not_normalise", declared=True, recorded=True, purpose="display"))


@pytest.mark.requirement("GM-GML-063")
def test_t_not_016(kernel: KernelProcess) -> None:
    r = refused(kernel.judge("not_merge", left="а", right="a"), "F-NOT-CONFUSABLE-MERGED")
    assert "confusable" in r.detail
    refused(kernel.judge("not_glyph", glyph="о", active=["o", "x"]), "F-NOT-GLYPH-COLLISION")
    ok(kernel.judge("not_glyph", glyph="z", active=["o", "x"]))


@pytest.mark.requirement("GM-GML-064")
def test_t_not_017(kernel: KernelProcess) -> None:
    refused(kernel.judge("not_channel", structural_channel=False, loss_declared=False), "F-NOT-CHANNEL-ABSENT")
    ok(kernel.judge("not_channel", structural_channel=False, loss_declared=True))


@pytest.mark.requirement("GM-GML-065")
def test_t_not_018(kernel: KernelProcess) -> None:
    r = refused(kernel.judge("not_controls", surface="a\u202eb"), "F-NOT-INVISIBLE-ADMITTED")
    assert r.field == "position 1"
    assert "BIDIRECTIONAL" in r.detail
    refused(kernel.judge("not_controls", surface="x\u200by"), "F-NOT-INVISIBLE-ADMITTED")
    ok(kernel.judge("not_controls", surface="x + y"))


@pytest.mark.requirement("GM-GML-066")
def test_t_not_019(kernel: KernelProcess) -> None:
    refused(kernel.judge("not_equal_printings", claimed="semantic identity"), "F-NOT-SURFACE-AS-IDENTITY")


@pytest.mark.requirement("GM-GML-067")
def test_t_not_020(kernel: KernelProcess) -> None:
    args = {"ambiguity_budget": 1, "exact_source_policy": "retain", "accessibility": ["speech", "braille"]}
    refused(kernel.judge("not_declaration", **args, proposition_bearing=True), "F-NOT-UNDECLARED-ENVIRONMENT")
    ok(kernel.judge("not_declaration", **args, proposition_bearing=True, claim_artifact="claim:1"))


@pytest.mark.requirement("GM-GML-068")
def test_t_not_021(kernel: KernelProcess) -> None:
    refused(
        kernel.judge(
            "not_alternative",
            original="byte-exact",
            accepted="code-point-exact",
            failed_component="source-fidelity-class",
        ),
        "F-NOT-ALTERNATIVE-AS-GRANT",
    )


@pytest.mark.requirement("GM-GML-069")
def test_t_not_022(kernel: KernelProcess) -> None:
    refused(kernel.judge("not_migrate", alters_parsing=True, identified=False), "F-NOT-MIGRATION-SILENT")
    ok(
        kernel.judge(
            "not_migrate", changed=["expr:3"], new_losses=[], review=["expr:3"], alters_parsing=True, identified=True
        )
    )


@pytest.mark.requirement("GM-GML-052", "GM-GML-055", "GM-GML-064")
def test_each_check_isolated(kernel: KernelProcess) -> None:
    r = refused(
        kernel.judge("not_profile", label="", items=ITEMS, recovery_target="exact-syntax", layers=1),
        "F-NOT-PROFILE-GUESSED",
    )
    assert r.field == "label"
    refused(
        kernel.judge("not_profile", label="p", items=ITEMS, recovery_target="best-effort", layers=1),
        "F-NOT-PROFILE-GUESSED",
    )
    r = refused(kernel.judge("not_contract", provided="vibes", claimed="vibes"), "F-NOT-CONTRACT-SUBSTITUTED")
    assert "seven contracts" in r.detail
    r = refused(
        kernel.judge("not_alternative", original="syntax", accepted="syntax", failed_component=""),
        "F-NOT-ALTERNATIVE-AS-GRANT",
    )
    assert r.field == "denial"
