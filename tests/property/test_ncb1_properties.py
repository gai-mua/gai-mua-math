"""Hypothesis properties of NCB-1 and JCS: decode inverts encode, strict decoding, sets ignore order, idempotence."""

from __future__ import annotations

import random

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from gaimua.canon import CanonError, jcs, ncb1
from gaimua.canon.nfc import nfc

texts = st.text(alphabet=st.characters(blacklist_categories=("Cs",)), max_size=6).map(nfc)
leaves: st.SearchStrategy[ncb1.Value] = st.one_of(
    st.just(ncb1.Null()),
    st.booleans().map(ncb1.Bool),
    st.integers(min_value=-(2**70), max_value=2**70).map(ncb1.Int),
    st.binary(max_size=8).map(ncb1.Bytes),
    texts.map(ncb1.Text),
)


def _canon_set(xs: list[ncb1.Value]) -> ncb1.Value:
    uniq = {ncb1.encode(x): x for x in xs}
    return ncb1.Set(tuple(uniq.values()))


def _seq(xs: list[ncb1.Value]) -> ncb1.Value:
    return ncb1.Seq(tuple(xs))


def _record(d: dict[int, ncb1.Value]) -> ncb1.Value:
    return ncb1.Record(tuple(d.items()))


def _sum(t: tuple[int, ncb1.Value]) -> ncb1.Value:
    return ncb1.Sum(t[0], t[1])


def _extend(inner: st.SearchStrategy[ncb1.Value]) -> st.SearchStrategy[ncb1.Value]:
    return st.one_of(
        st.lists(inner, max_size=4).map(_seq),
        st.lists(inner, max_size=4).map(_canon_set),
        st.dictionaries(st.integers(min_value=0, max_value=40), inner, max_size=4).map(_record),
        st.tuples(st.integers(min_value=0, max_value=300), inner).map(_sum),
    )


values = st.recursive(leaves, _extend, max_leaves=12)


@pytest.mark.requirement("GM-ART-013")
@settings(max_examples=400, deadline=None)
@given(values)
def test_decode_inverts_encode(v: ncb1.Value) -> None:
    b = ncb1.encode(v)
    assert ncb1.encode(ncb1.decode(b)) == b


@pytest.mark.requirement("GM-ART-013")
@settings(max_examples=300, deadline=None)
@given(st.binary(max_size=24))
def test_decode_is_strict(b: bytes) -> None:
    try:
        v = ncb1.decode(b)
    except CanonError:
        return
    assert ncb1.encode(v) == b


@pytest.mark.requirement("GM-ART-013")
@settings(max_examples=200, deadline=None)
@given(st.lists(leaves, max_size=5, unique_by=ncb1.encode), st.integers(min_value=0, max_value=2**32))
def test_set_order_irrelevant(xs: list[ncb1.Value], seed: int) -> None:
    ys = list(xs)
    random.Random(seed).shuffle(ys)
    assert ncb1.encode(ncb1.Set(tuple(xs))) == ncb1.encode(ncb1.Set(tuple(ys)))


scalars = st.one_of(
    st.none(),
    st.booleans(),
    st.integers(min_value=-(2**53 - 1), max_value=2**53 - 1),
    st.text(alphabet=st.characters(blacklist_categories=("Cs",)), max_size=5),
)
keys = st.text(alphabet=st.characters(blacklist_categories=("Cs",)), max_size=4)


def _json_extend(inner: st.SearchStrategy[jcs.Json]) -> st.SearchStrategy[jcs.Json]:
    return st.one_of(st.lists(inner, max_size=4), st.dictionaries(keys, inner, max_size=4))


json_values: st.SearchStrategy[jcs.Json] = st.recursive(scalars, _json_extend, max_leaves=10)


@pytest.mark.requirement("GM-ART-012")
@settings(max_examples=400, deadline=None)
@given(json_values)
def test_jcs_idempotent(v: jcs.Json) -> None:
    text = jcs.canonical(v)
    assert jcs.canonical(jcs.parse(text)) == text
