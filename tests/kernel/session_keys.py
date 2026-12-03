"""The authority key of a test session, generated in memory and pinned in the test kernel (never stored)."""

from __future__ import annotations

import json
import tempfile
from pathlib import Path

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

from gaimua.receipts import public_hex

AUTHORITY = Ed25519PrivateKey.generate()
KEYS_FILE = Path(tempfile.mkdtemp(prefix="gaimua-test-keys-")) / "authority-keys.json"
KEYS_FILE.write_text(json.dumps({"keys": [public_hex(AUTHORITY)]}), encoding="utf-8")
