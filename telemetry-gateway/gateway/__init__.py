"""Telemetry gateway Python runtime.

* :mod:`gateway.leb128` — strict/lenient LEB128 codecs and the per-connection
  streaming state machine, a direct port of the Lean reference.
* :mod:`gateway.gateway` — the multiplexing gateway: handshake-locked
  dialects, a shared bounded decode buffer, per-connection pause and fault
  isolation.
"""

from .leb128 import (
    LENIENT,
    STRICT,
    Decoded,
    LebError,
    NonCanonical,
    Overflow,
    StreamDecoder,
    TooManyBytes,
    Truncated,
    decode_all,
    decode_one,
    encode,
    try_decode,
)
from .gateway import (
    DEFAULT_BUFFER_BYTES,
    DEFAULT_CONNECTIONS,
    BufferFull,
    Delivery,
    Gateway,
    SharedBuffer,
)

__all__ = [
    "LENIENT",
    "STRICT",
    "Decoded",
    "LebError",
    "NonCanonical",
    "Overflow",
    "StreamDecoder",
    "TooManyBytes",
    "Truncated",
    "decode_all",
    "decode_one",
    "encode",
    "try_decode",
    "BufferFull",
    "Delivery",
    "Gateway",
    "SharedBuffer",
    "DEFAULT_BUFFER_BYTES",
    "DEFAULT_CONNECTIONS",
]
