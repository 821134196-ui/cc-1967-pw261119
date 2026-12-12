"""The multiplexing telemetry gateway.

A single :class:`Gateway` fans one physical byte stream out across many
logical connections. Each connection owns a :class:`~gateway.leb128.
StreamDecoder` whose dialect is frozen by its handshake, so a version switch
that happens while a record is half received cannot reinterpret the bytes
already in flight.

Two runtime guarantees are the point of this module:

* **Per-connection pause.** A paused connection refuses bytes without
  consuming them; its neighbours keep flowing.
* **Fault isolation.** A malformed record severs only the connection that
  produced it. The bad bytes and everything after them for that connection are
  returned unconsumed, the connection is marked broken, and every other
  connection continues to deliver normally.

All connections draw their working memory from one :class:`SharedBuffer`
sized to the spec (1,024 connections sharing 4 MiB).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, NamedTuple, Optional

from .leb128 import LENIENT, STRICT, LebError, StreamDecoder

#: Default shared decode budget: four mebibytes.
DEFAULT_BUFFER_BYTES: int = 4 * 1024 * 1024

#: Default connection count from the capacity spec.
DEFAULT_CONNECTIONS: int = 1024


class BufferFull(RuntimeError):
    """Raised when the shared buffer cannot admit an incoming block."""


class SharedBuffer:
    """A bounded byte pool with high-water-mark accounting.

    Incoming bytes are admitted as fixed-size *blocks*. A block is reserved
    before a connection decodes it and released the moment decoding finishes,
    so steady-state memory is roughly ``inflight_blocks * block_size`` plus the
    few partial-record bytes each connection retains. The pool never lets the
    live reservation exceed its capacity; :meth:`reserve` raises
    :class:`BufferFull` instead, which is the gateway's backpressure signal.
    """

    __slots__ = ("capacity", "block_size", "_inflight", "_peak")

    def __init__(self, capacity: int = DEFAULT_BUFFER_BYTES,
                 block_size: int = 4096) -> None:
        if block_size <= 0:
            raise ValueError("block_size must be positive")
        self.capacity = capacity
        self.block_size = block_size
        self._inflight = 0
        self._peak = 0

    def _blocks_for(self, nbytes: int) -> int:
        if nbytes <= 0:
            return 0
        return (nbytes + self.block_size - 1) // self.block_size

    def reserve(self, nbytes: int) -> int:
        """Reserve room for ``nbytes``; return the number of blocks charged."""
        blocks = self._blocks_for(nbytes)
        need = blocks * self.block_size
        if self._inflight + need > self.capacity:
            raise BufferFull(
                f"need {need} bytes, {self._inflight} of {self.capacity} live"
            )
        self._inflight += need
        if self._inflight > self._peak:
            self._peak = self._inflight
        return blocks

    def release(self, blocks: int) -> None:
        """Release a reservation previously taken with :meth:`reserve`."""
        self._inflight -= blocks * self.block_size
        if self._inflight < 0:  # defensive; a bug in callers only
            self._inflight = 0

    @property
    def inflight(self) -> int:
        """Bytes currently reserved."""
        return self._inflight

    @property
    def peak(self) -> int:
        """High-water mark of bytes ever simultaneously reserved."""
        return self._peak

    @property
    def headroom(self) -> int:
        return self.capacity - self._inflight


class Delivery(NamedTuple):
    """The outcome of feeding one chunk to one connection."""

    conn_id: int
    values: List[int]
    tail: bytes
    paused: bool
    broken: bool


@dataclass
class _Conn:
    decoder: StreamDecoder
    canonical: bool
    # Partial-record bytes retained across chunks; counted toward the pool.
    partial_bytes: int = 0
    delivered: int = 0
    failures: int = 0
    paused_seen: int = 0


@dataclass
class Gateway:
    """A multiplexing gateway over a single shared :class:`SharedBuffer`."""

    buffer: SharedBuffer = field(default_factory=SharedBuffer)
    decoders: Dict[int, _Conn] = field(default_factory=dict)

    # -- connection management -------------------------------------------- #

    def handshake(self, conn_id: int, canonical: bool) -> None:
        """Open a connection and lock its dialect for its whole lifetime.

        ``canonical=True`` selects the strict (new) dialect; ``False`` the
        lenient (old) one. The choice cannot be changed afterwards, which is
        what keeps a half-received counter stable across a runtime switch.
        Re-handshaking an existing id is rejected rather than silently
        changing its dialect.
        """
        if conn_id in self.decoders:
            raise ValueError(f"connection {conn_id} already handshaken")
        self.decoders[conn_id] = _Conn(
            decoder=StreamDecoder(canonical), canonical=canonical
        )

    def _require(self, conn_id: int) -> _Conn:
        try:
            return self.decoders[conn_id]
        except KeyError:
            raise KeyError(f"unknown connection {conn_id}") from None

    def pause(self, conn_id: int) -> None:
        conn = self._require(conn_id)
        if not conn.decoder.paused:
            conn.paused_seen += 1
        conn.decoder.pause()

    def resume(self, conn_id: int) -> None:
        self._require(conn_id).decoder.resume()

    def is_paused(self, conn_id: int) -> bool:
        return self._require(conn_id).decoder.paused

    def is_broken(self, conn_id: int) -> bool:
        return self._require(conn_id).decoder.broken

    def dialect(self, conn_id: int) -> bool:
        return self._require(conn_id).canonical

    # -- data path --------------------------------------------------------- #

    def deliver(self, conn_id: int, chunk: bytes) -> Delivery:
        """Admit ``chunk`` for one connection and decode it under backpressure.

        One block reservation covers the admitted chunk for the duration of
        the call and is released when decoding returns. Bytes retained for a
        partial record are not re-reserved: their worst case is five bytes per
        connection (1024 × 5 = 5 KiB against a 4 MiB pool), and they are
        tracked separately in :meth:`stats` as ``partial_bytes``. Paused and
        broken connections consume nothing and return the whole chunk as
        ``tail``.
        """
        conn = self._require(conn_id)
        dec = conn.decoder

        if dec.paused or dec.broken:
            return Delivery(
                conn_id, [], bytes(chunk), dec.paused, dec.broken
            )

        blocks = self.buffer.reserve(len(chunk))
        try:
            values, tail = dec.feed(chunk)
            retained = dec.buffered_len
            conn.partial_bytes = retained
            conn.delivered += len(values)
            if dec.broken:
                conn.failures += 1
            # Sanity: the invariant promised by the Lean `Inv` proof.
            if retained > 5:  # pragma: no cover - cannot happen by construction
                raise AssertionError("partial record exceeded five bytes")
            return Delivery(conn_id, values, tail, False, dec.broken)
        finally:
            self.buffer.release(blocks)

    # -- introspection ----------------------------------------------------- #

    @property
    def connection_count(self) -> int:
        return len(self.decoders)

    def stats(self) -> Dict[str, int]:
        """Aggregate counters across every connection."""
        delivered = sum(c.delivered for c in self.decoders.values())
        failures = sum(c.failures for c in self.decoders.values())
        partial = sum(c.partial_bytes for c in self.decoders.values())
        broken = sum(1 for c in self.decoders.values() if c.decoder.broken)
        paused = sum(1 for c in self.decoders.values() if c.decoder.paused)
        return {
            "connections": self.connection_count,
            "delivered": delivered,
            "failures": failures,
            "broken": broken,
            "paused": paused,
            "partial_bytes": partial,
            "buffer_peak": self.buffer.peak,
            "buffer_capacity": self.buffer.capacity,
        }


__all__ = [
    "BufferFull",
    "SharedBuffer",
    "Gateway",
    "Delivery",
    "DEFAULT_BUFFER_BYTES",
    "DEFAULT_CONNECTIONS",
    "LENIENT",
    "STRICT",
    "LebError",
]
