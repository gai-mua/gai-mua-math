"""SHA-512 and Ed25519 verification in the Lean kernel, against Python `hashlib` and `cryptography` (D31)."""

from __future__ import annotations

import hashlib
import random

import pytest
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

from gaimua import outcome
from gaimua.kernel_client import KernelProcess
from gaimua.receipts import public_hex

pytestmark = pytest.mark.lean
# RFC 8032 §7.1, TEST 1 (empty message)
RFC_PK = "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
RFC_SIG = (
    "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
    "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
)


def ok(o: outcome.Outcome) -> object:
    assert isinstance(o, outcome.Success), o
    return o.value


def test_sha512(kernel: KernelProcess) -> None:
    rng = random.Random(512)
    for n in (0, 1, 55, 111, 112, 127, 128, 129, 239, 240, 1000):
        m = bytes(rng.randrange(256) for _ in range(n))
        assert ok(kernel.judge("sha512", message=m.hex())) == hashlib.sha512(m).hexdigest(), n


@pytest.mark.requirement("GM-PRM-002")
def test_ed25519(kernel: KernelProcess) -> None:
    assert ok(kernel.judge("ed25519_verify", key=RFC_PK, message="", signature=RFC_SIG)) is True
    rng = random.Random(25519)
    for _ in range(8):
        k = Ed25519PrivateKey.generate()
        m = bytes(rng.randrange(256) for _ in range(rng.randrange(80)))
        sig = k.sign(m)
        assert ok(kernel.judge("ed25519_verify", key=public_hex(k), message=m.hex(), signature=sig.hex())) is True
        flipped = bytes([sig[0] ^ 1]) + sig[1:]
        assert ok(kernel.judge("ed25519_verify", key=public_hex(k), message=m.hex(), signature=flipped.hex())) is False
        other = (m + b"x").hex()
        assert ok(kernel.judge("ed25519_verify", key=public_hex(k), message=other, signature=sig.hex())) is False
        wrong = public_hex(Ed25519PrivateKey.generate())
        assert ok(kernel.judge("ed25519_verify", key=wrong, message=m.hex(), signature=sig.hex())) is False
    assert ok(kernel.judge("ed25519_verify", key=RFC_PK, message="", signature=RFC_SIG[:-2])) is False
