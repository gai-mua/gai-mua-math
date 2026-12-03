"""Appendix B: every generated record type accepts its positive example and refuses its negative example."""

from __future__ import annotations

from typing import Any

import pytest

from gaimua.canon import jcs
from gaimua.records import ARR, OPT, REQ, Record, SchemaError
from gaimua.records._generated import REGISTRY


@pytest.mark.requirement("GM-ART-018")
def test_record_round_trip(record_vectors: dict[str, Any]) -> None:
    entries = record_vectors["entries"]
    assert len(entries) == len(REGISTRY)
    for e in entries:
        cls = REGISTRY[e["cand_id"]]
        assert jcs.canonical(cls.from_json(e["positive"]).to_json()) == e["positive_canonical"], e["cand_id"]
        if "negative" in e:
            refused = False
            try:
                cls.from_json(e["negative"])
            except SchemaError:
                refused = True
            assert refused == e["negative_refused"], e["cand_id"]


@pytest.mark.requirement("GM-ART-015")
def test_absent_distinct_from_null() -> None:
    cls = next(c for c in REGISTRY.values() if issubclass(c, Record) and any(k == OPT for _, _, k in c.SPEC))
    assert issubclass(cls, Record)
    wire = next(w for w, _, k in cls.SPEC if k == OPT)
    base: dict[str, Any] = {w: ([] if k == ARR else "x") for w, _, k in cls.SPEC if k in (REQ, ARR)}
    absent = cls.from_json(base).to_json()
    null = cls.from_json({**base, wire: None}).to_json()
    assert wire not in absent
    assert null[wire] is None
    assert jcs.canonical(absent) != jcs.canonical(null)
