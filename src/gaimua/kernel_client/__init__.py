"""The client of the Lean kernel service `gaimua-kernel` (BUILD-SOFTWARE §2.3; L2 of the layer table).

The Python orchestrator never judges mathematics: it sends a request, and the Lean kernel answers. The client
holds the kernel processes, bounds each call by wall-clock time and resident memory, and checks every reply before
handing it on: the reply is RFC 8785 canonical, answers the request it was sent for, carries the request digest
that Python computes independently (`F-BRG-DIGEST-UNCHECKED`), and carries the kernel consistency hash pinned when
the process started. A reply that fails any of these checks becomes `InternalFailure`; nothing in it is used.
"""

from gaimua.kernel_client.pool import KernelPool
from gaimua.kernel_client.process import KernelConfig, KernelProcess, KernelReply

__all__ = ["KernelConfig", "KernelPool", "KernelProcess", "KernelReply"]
