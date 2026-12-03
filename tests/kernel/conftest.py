from __future__ import annotations

from collections.abc import Iterator

import pytest
from session_keys import KEYS_FILE

from gaimua.kernel_client import KernelConfig, KernelProcess

CONFIG = KernelConfig(authority_keys=KEYS_FILE)


@pytest.fixture(scope="session")
def kernel() -> Iterator[KernelProcess]:
    if not CONFIG.executable.is_file():
        pytest.skip("gaimua-kernel is not built")
    with KernelProcess(CONFIG) as k:
        yield k
