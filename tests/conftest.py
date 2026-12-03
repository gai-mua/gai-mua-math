from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import pytest

PROJECT = Path(__file__).resolve().parents[1]
VECTORS = PROJECT / "work" / "vectors"


@pytest.fixture(scope="session")
def canonical_vectors() -> dict[str, Any]:
    return json.loads((VECTORS / "canonical-v1.json").read_text(encoding="utf-8"))


@pytest.fixture(scope="session")
def record_vectors() -> dict[str, Any]:
    return json.loads((VECTORS / "records-v1.json").read_text(encoding="utf-8"))
