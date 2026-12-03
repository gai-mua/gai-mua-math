from __future__ import annotations

from collections.abc import Iterator

import pytest

from gaimua.kernel_client import KernelConfig, KernelProcess

CONFIG = KernelConfig()  # the judgments of these tests need no authority keys


@pytest.fixture(scope="session")
def kernel() -> Iterator[KernelProcess]:
    if not CONFIG.executable.is_file():
        pytest.skip("gaimua-kernel is not built")
    with KernelProcess(CONFIG) as k:
        yield k
