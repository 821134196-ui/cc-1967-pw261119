"""LEB128 (UInt32, little-endian, 7-bit groups, LSB-first) codecs.

This module is a line-for-line port of the Lean reference in
``lean/Telemetry/LEB128.lean`` and the streaming state machine in
``lean/Telemetry/Incremental.lean``. The two share one framing:

* :data:`STRICT` (the new gateway) accepts only the shortest, canonical
  encoding: no redundant zero high groups, and a fifth byte only when it
  carries value bits.
* :data:`LENIENT` (the old gateway) tolerates empty high groups, but never
  crosses five bytes and never accepts a value exceeding 32 bits.

Both dialects preserve the unconsumed tail on success, encode with the same
canonical (shortest) representation, and never emit or accept more than five
bytes for a 32-bit value.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Final, List, Optional, Tuple

#: Largest value that fits in 32 bits.
MAX_UINT32: Final[int] = (1 << 32) - 1

#: Payload bits per wire byte.
GROUP_BITS: Final[int] = 7

#: Maximum number of wire bytes for a UInt32 LEB128 value.
MAX_BYTES: Final[int] = 5

#: Continuation bit: set on every byte except the terminating one.
_CONT_BIT: Final[int] = 0x80

#: Mask of the seven payload bits of a wire byte.
_PAYLOAD_MASK: Final[int] = 0x7F

#: Dialect tags. The bool values match the Lean ``canonical : Bool`` flag.
STRICT: Final[bool] = True
LENIENT: Final[bool] = False


class LebError(ValueError):
    """Base class for every decode failure.

    The byte index is relative to the start of the logical record, never the
    enclosing chunk, so the error location is independent of chunking.
    """

    def __init__(self, reason: str, offset: int) -> None:
        super().__init__(f"{reason} at record byte {offset}")
        self.reason = reason
        self.offset = offset


class NonCanonical(LebError):
    """A strict decoder met a redundant zero high group."""

    def __init__(self, offset: int) -> None:
        super().__init__("non-canonical zero high group", offset)


class Overflow(LebError):
    """The decoded value exceeds the 32-bit ceiling."""

    def __init__(self, offset: int) -> None:
        super().__init__("value exceeds UInt32", offset)


class TooManyBytes(LebError):
    """A sixth byte would be needed (a fifth continuation was seen)."""

    def __init__(self, offset: int) -> None:
        super().__init__("record longer than five bytes", offset)


class Truncated(LebError):
    """The chunk ended inside a record; more bytes are expected."""

    def __init__(self, offset: int) -> None:
        super().__init__("truncated record", offset)


def _payload(b: int) -> int:
    return b & _PAYLOAD_MASK


def _is_terminator(b: int) -> bool:
    return not (b & _CONT_BIT)


# --------------------------------------------------------------------------- #
# Whole-input reference (mirrors LEB128.decodeLoop)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True)
class Decoded:
    """A successful whole-input decode: value plus the untouched tail."""

    value: int
    rest: bytes


def decode_one(canonical: bool, data: bytes) -> Decoded:
    """Decode exactly one record from the front of ``data``.

    Mirrors ``LEB128.decodeLoop``. On success the unconsumed suffix is
    returned as :attr:`Decoded.rest`; failures raise a :class:`LebError`
    subclass. An empty input or an unterminated record raises
    :class:`Truncated`.
    """
    acc = 0
    shift = 0
    i = 0
    n = len(data)
    while True:
        if i >= n:
            raise Truncated(i)
        b = data[i]
        acc = acc + _payload(b) * (1 << shift)
        if _is_terminator(b):
            if canonical and shift > 0 and _payload(b) == 0:
                raise NonCanonical(i)
            if acc > MAX_UINT32:
                raise Overflow(i)
            return Decoded(acc, data[i + 1 :])
        shift = shift + GROUP_BITS
        if shift >= GROUP_BITS * MAX_BYTES:
            # A fifth continuation byte would demand a sixth.
            raise TooManyBytes(i)
        i += 1


def decode_all(canonical: bool, data: bytes) -> List[int]:
    """Decode a buffer holding zero or more complete, adjacent records."""
    out: List[int] = []
    rest = data
    while rest:
        d = decode_one(canonical, rest)
        out.append(d.value)
        rest = d.rest
    return out


def try_decode(canonical: bool, data: bytes) -> Optional[Decoded]:
    """Decode one record, returning ``None`` instead of raising."""
    try:
        return decode_one(canonical, data)
    except LebError:
        return None


# --------------------------------------------------------------------------- #
# Canonical encoding (mirrors LEB128.encode / encodeGo)
# --------------------------------------------------------------------------- #


def encode(value: int) -> bytes:
    """Canonically encode an in-range value.

    Zero is the single byte ``0x00``; every other value uses the shortest
    possible sequence. This is the representation both dialects emit, which is
    why re-encoding a leniently decoded value yields the strict shortest form.
    """
    if not 0 <= value <= MAX_UINT32:
        raise Overflow(0)
    if value == 0:
        return b"\x00"
    out = bytearray()
    n = value
    while n != 0:
        low = n % 128
        high = n // 128
        out.append(low | (_CONT_BIT if high != 0 else 0))
        n = high
    return bytes(out)


# --------------------------------------------------------------------------- #
# Streaming state machine (mirrors Telemetry.Incremental)
# --------------------------------------------------------------------------- #


class _Step(Enum):
    CONT = "cont"
    COMPLETE = "complete"
    REJECT = "reject"
    REFUSE = "refuse"


@dataclass
class _StepResult:
    kind: _Step
    value: int = 0
    state: Optional["StreamDecoder"] = None


class StreamDecoder:
    """Per-connection incremental LEB128 decoder.

    The dialect is fixed for the life of the decoder at construction (the
    handshake decides it). A runtime version switch therefore cannot change
    the meaning of a half-received counter: the in-flight state keeps decoding
    under its original dialect until the record terminates.

    The structural invariant, proved as ``Telemetry.Incremental.Inv`` in Lean,
    is maintained here: at most :data:`MAX_BYTES` bytes are ever buffered and
    ``shift == GROUP_BITS * len(buffered)``.
    """

    __slots__ = ("canonical", "acc", "shift", "_buffered_len",
                 "paused", "broken")

    def __init__(self, canonical: bool) -> None:
        self.canonical: bool = canonical
        self.acc: int = 0
        self.shift: int = 0
        # Length of the in-flight record; the Lean invariant only needs the
        # count (shift == GROUP_BITS * buffered_len), not the bytes themselves,
        # so we track an integer rather than appending to a bytearray.
        self._buffered_len: int = 0
        self.paused: bool = False
        self.broken: bool = False

    # -- lifecycle --------------------------------------------------------- #

    def pause(self) -> None:
        """Pause delivery; further :meth:`feed` calls refuse all bytes."""
        self.paused = True

    def resume(self) -> None:
        """Resume delivery; the in-flight record and dialect are untouched."""
        self.paused = False

    def _reset(self) -> None:
        self.acc = 0
        self.shift = 0
        self._buffered_len = 0

    # -- one byte (mirrors Incremental.step) ------------------------------- #

    def _step(self, b: int) -> _StepResult:
        if self.paused:
            return _StepResult(_Step.REFUSE, state=self)
        acc = self.acc + _payload(b) * (1 << self.shift)
        if _is_terminator(b):
            guard = (
                self.canonical and self.shift > 0 and _payload(b) == 0
            )
            if guard or acc > MAX_UINT32:
                return _StepResult(_Step.REJECT, state=self)
            self._reset()
            return _StepResult(_Step.COMPLETE, value=acc, state=self)
        if self.shift + GROUP_BITS >= GROUP_BITS * MAX_BYTES:
            return _StepResult(_Step.REJECT, state=self)
        self.acc = acc
        self.shift += GROUP_BITS
        self._buffered_len += 1
        return _StepResult(_Step.CONT, state=self)

    # -- a chunk (mirrors Incremental.feedChunk) --------------------------- #

    def feed(self, chunk: bytes) -> Tuple[List[int], bytes]:
        """Fold ``chunk`` through the state machine one byte at a time.

        Returns ``(values, tail)`` where ``values`` are every record completed
        within this chunk, in order, and ``tail`` is the unconsumed suffix.

        * On a paused connection no bytes are consumed: ``tail`` is the whole
          chunk and ``values`` is empty.
        * On a malformed record the decoder becomes ``broken``: the offending
          record is not delivered, all later bytes stay in ``tail`` (so the
          gateway can sever this connection without touching its neighbours),
          and every subsequent :meth:`feed` refuses.
        * Otherwise completed records are reported and the final partial
          record remains buffered for the next call.

        The inner loop inlines :meth:`_step` (same branch order, same guards)
        to avoid a per-byte method and dataclass allocation; the two are kept
        in lockstep so the Lean ``step``/``feedChunk`` correspondence still
        reads directly from :meth:`_step`.
        """
        if self.paused or self.broken:
            return [], bytes(chunk)
        canonical = self.canonical
        acc = self.acc
        shift = self.shift
        blen = self._buffered_len
        values: List[int] = []
        n = len(chunk)
        i = 0
        while i < n:
            b = chunk[i]
            payload = b & 0x7F
            acc = acc + payload * (1 << shift)
            if not (b & 0x80):                       # terminator
                if (canonical and shift > 0 and payload == 0) or \
                        acc > MAX_UINT32:
                    self.broken = True
                    # Persist nothing for the rejected record.
                    self.acc = 0
                    self.shift = 0
                    self._buffered_len = 0
                    return values, bytes(chunk[i:])
                values.append(acc)
                acc = 0
                shift = 0
                blen = 0
                i += 1
                continue
            # Continuation byte: enforce the five-byte ceiling.
            if shift + GROUP_BITS >= GROUP_BITS * MAX_BYTES:
                self.broken = True
                self.acc = 0
                self.shift = 0
                self._buffered_len = 0
                return values, bytes(chunk[i:])
            shift += GROUP_BITS
            blen += 1
            i += 1
        # Persist the in-flight partial record for the next call.
        self.acc = acc
        self.shift = shift
        self._buffered_len = blen
        return values, b""

    @property
    def buffered_len(self) -> int:
        """Bytes currently held for the in-flight (partial) record."""
        return self._buffered_len
