"""Chapter 19 conformance tests T-BYT-001 ... T-BYT-007 on the shared vectors (§19.8)."""

from __future__ import annotations

import hashlib
from typing import Any

import pytest

from gaimua.canon import CanonError, descriptor, frame, jcs, ncb1
from gaimua.canon import _unicode_data as ud
from gaimua.canon.nfc import nfc, normalise


def _encode(d: Any) -> str:
    return ncb1.encode(descriptor.to_value(d)).hex()


@pytest.mark.requirement("GM-ART-018")
def test_registries_shared(canonical_vectors: dict[str, Any]) -> None:
    assert [tuple(x) for x in canonical_vectors["domains"]] == list(frame.DOMAINS.items())
    assert canonical_vectors["legacy_domains"] == list(frame.LEGACY_DOMAINS)
    assert canonical_vectors["unicode"] == {"version": ud.VERSION, "digest": ud.DIGEST}


@pytest.mark.requirement("GM-ART-016")
def test_sha256_vectors(canonical_vectors: dict[str, Any]) -> None:
    for v in canonical_vectors["sha256"]:
        src = v["input"]
        data = src["ascii"].encode() if "ascii" in src else (src["repeat"] * src["count"]).encode()
        assert hashlib.sha256(data).hexdigest() == v["expected"], v["id"]


@pytest.mark.requirement("GM-ART-012", "GM-ART-015")
def test_jcs_vectors(canonical_vectors: dict[str, Any]) -> None:
    for v in canonical_vectors["jcs"]:
        if "reject" in v:
            with pytest.raises(CanonError) as e:
                jcs.parse(v["input"])
            assert e.value.code == v["reject"], v["id"]
        else:
            assert jcs.canonical(jcs.parse(v["input"])) == v["expected"], v["id"]


@pytest.mark.requirement("GM-ART-017")
def test_nfc_vectors(canonical_vectors: dict[str, Any]) -> None:
    for v in canonical_vectors["nfc"]:
        assert nfc(v["input"]) == v["expected"], v["id"]


@pytest.mark.requirement("GM-ART-017")
def test_t_byt_006_nfkc_refused() -> None:
    math_a = "\U0001d44e"
    with pytest.raises(CanonError) as e:
        normalise(math_a, "NFKC")
    assert e.value.code == "F-BYT-NFKC-APPLIED"
    assert nfc(math_a) == math_a
    assert nfc(math_a) != "a"


@pytest.mark.requirement("GM-ART-013", "GM-ART-015", "GM-ART-018")
def test_ncb1_encode_vectors(canonical_vectors: dict[str, Any]) -> None:
    for v in canonical_vectors["ncb1_encode"]:
        if "reject" in v:
            with pytest.raises(CanonError) as e:
                _encode(v["value"])
            assert e.value.code == v["reject"], v["id"]
        else:
            assert _encode(v["value"]) == v["expected"], v["id"]


@pytest.mark.requirement("GM-ART-013")
def test_ncb1_decode_vectors(canonical_vectors: dict[str, Any]) -> None:
    for v in canonical_vectors["ncb1_decode"]:
        b = bytes.fromhex(v["hex"])
        if "reject" in v:
            with pytest.raises(CanonError) as e:
                ncb1.decode(b, v["policy"])
            assert e.value.code == v["reject"], v["id"]
        else:
            assert ncb1.encode(ncb1.decode(b, v["policy"])) == b, v["id"]


@pytest.mark.requirement("GM-ART-013", "GM-ART-018")
def test_t_byt_002_negative_pairs(canonical_vectors: dict[str, Any]) -> None:
    for v in canonical_vectors["ncb1_pairs"]:
        a, b = _encode(v["a"]), _encode(v["b"])
        assert (a, b) == (v["a_hex"], v["b_hex"]), v["id"]
        assert a != b, v["id"]


@pytest.mark.requirement("GM-ART-012", "GM-ART-014")
def test_frames(canonical_vectors: dict[str, Any]) -> None:
    for v in canonical_vectors["frames"]:
        args = (
            v["domain"],
            v["schema_id"],
            bytes.fromhex(v["schema_digest"]),
            v["profile"],
            bytes.fromhex(v["payload_hex"]),
        )
        if "reject" in v:
            with pytest.raises(CanonError) as e:
                frame.frame(*args)
            assert e.value.code == v["reject"], v["id"]
        else:
            assert frame.frame(*args).hex() == v["frame_hex"], v["id"]
            assert frame.digest(*args).hex == v["expected"], v["id"]


@pytest.mark.requirement("GM-ART-012")
def test_t_byt_001_profile_substitution() -> None:
    one = ncb1.encode(ncb1.Int(1))
    with pytest.raises(CanonError) as e:
        frame.digest("GAI-MUA/ENGINE-VALUE/v1", "s", b"", frame.JCS, one)
    assert e.value.code == "F-BYT-PROFILE-SUBSTITUTED"
    with pytest.raises(CanonError) as e:
        frame.digest("GAI-MUA/JCS/MANIFEST/v1", "s", b"", frame.NCB1, b"{}")
    assert e.value.code == "F-BYT-PROFILE-SUBSTITUTED"
    assert frame.digest("GAI-MUA/ENGINE-VALUE/v1", "s", b"", frame.NCB1, one).profile == frame.NCB1


@pytest.mark.requirement("GM-ART-014")
def test_t_byt_003_domain_reuse_refused() -> None:
    d = frame.digest(frame.ENVELOPE_DOMAIN, "s", b"", frame.NCB1, b"\x00")
    assert frame.accept(d, frame.ENVELOPE_DOMAIN) == d
    with pytest.raises(CanonError) as e:
        frame.accept(d, frame.EVOLUTION_DOMAIN)
    assert e.value.code == "F-BYT-DOMAIN-REUSED"


@pytest.mark.requirement("GM-ART-015")
def test_t_byt_004_float_and_absent_null() -> None:
    with pytest.raises(CanonError) as e:
        ncb1.encode(ncb1.Int(1.5))  # type: ignore[arg-type]
    assert e.value.code == "F-BYT-FLOAT-ADMITTED"
    with pytest.raises(CanonError) as e:
        jcs.parse("[0.5]")
    assert e.value.code == "F-BYT-FLOAT-ADMITTED"
    absent = ncb1.encode(ncb1.Record(()))
    null = ncb1.encode(ncb1.Record(((1, ncb1.Null()),)))
    assert absent != null


@pytest.mark.requirement("GM-ART-016")
def test_t_byt_005_algorithm_recorded() -> None:
    d = frame.digest("GAI-MUA/ENGINE-VALUE/v1", "s", b"", frame.NCB1, b"\x00")
    assert d.to_json()["algorithm"] == "sha-256"
    with pytest.raises(CanonError) as e:
        frame.Digest.from_json({"digest": d.hex, "domain": d.domain, "profile": d.profile})
    assert e.value.code == "F-BYT-ALGORITHM-UNRECORDED"
