"""Pytest plugin: one test receipt per test, with the requirement identifiers it names.

With `--gaimua-receipts FILE` the plugin writes a JSON document listing, for every test, its node id, outcome and
requirement identifiers (from `@pytest.mark.requirement`). The matrix generator binds a requirement to a passing
receipt only when the test itself names the requirement (`F-TRC-TEST-UNNAMED`).
"""

from __future__ import annotations

import json
import platform
import sys
from pathlib import Path
from typing import Any

import pytest

from gaimua.trace import REQUIREMENT_ID

_RECEIPTS: dict[str, dict[str, Any]] = {}
_STASH_KEY = pytest.StashKey[list[str]]()


def pytest_addoption(parser: pytest.Parser) -> None:
    """Register `--gaimua-receipts`."""
    parser.addoption("--gaimua-receipts", default=None, help="write the test receipts of this run to FILE (JSON)")


def pytest_collection_modifyitems(items: list[pytest.Item]) -> None:
    """Read and check the requirement identifiers of every collected test."""
    for item in items:
        ids: list[str] = []
        for m in item.iter_markers(name="requirement"):
            for a in m.args:
                if not isinstance(a, str) or not REQUIREMENT_ID.match(a):
                    raise pytest.UsageError(f"{item.nodeid}: not a requirement identifier: {a!r}")
                ids.append(a)
        item.stash[_STASH_KEY] = sorted(set(ids))


def pytest_runtest_logreport(report: pytest.TestReport) -> None:
    """Fold the setup, call and teardown reports of a test into one outcome."""
    rec = _RECEIPTS.setdefault(report.nodeid, {"nodeid": report.nodeid, "outcome": "passed"})
    if report.failed:
        rec["outcome"] = "failed"
    elif report.skipped and rec["outcome"] == "passed":
        rec["outcome"] = "skipped"


def pytest_runtest_setup(item: pytest.Item) -> None:
    """Attach the requirement identifiers to the receipt of the test."""
    rec = _RECEIPTS.setdefault(item.nodeid, {"nodeid": item.nodeid, "outcome": "passed"})
    rec["requirements"] = item.stash.get(_STASH_KEY, list[str]())


def pytest_sessionfinish(session: pytest.Session) -> None:
    """Write the receipts when `--gaimua-receipts` is given."""
    out = session.config.getoption("--gaimua-receipts")
    if not out:
        return
    doc = {
        "python": platform.python_version(),
        "implementation": sys.implementation.name,
        "receipts": sorted(_RECEIPTS.values(), key=lambda r: r["nodeid"]),
    }
    Path(out).write_text(json.dumps(doc, ensure_ascii=False, sort_keys=True, indent=1) + "\n", encoding="utf-8")
