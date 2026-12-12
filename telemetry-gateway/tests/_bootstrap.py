"""Shared bootstrap for tests run under ``python3 -I``.

Isolated mode drops ``sys.path`` manipulation from the environment, so tests
must put the repository root on the path explicitly. Everything here is
standard-library only.
"""

import os
import random
import sys

_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if _ROOT not in sys.path:
    sys.path.insert(0, _ROOT)

from gateway import leb128  # noqa: E402
from gateway import gateway as gw  # noqa: E402

def all_splits(blob: bytes, rng=None):
    """Yield every distinct chunking of ``blob`` into 1..len(blob) chunks.

    For longer inputs a full partition enumeration explodes, so callers pass a
    seeded ``random.Random`` and this helper yields a fixed, deterministic
    sample of cut positions instead. Short inputs (up to six bytes) are
    enumerated exhaustively so every boundary is exercised.
    """
    n = len(blob)
    if n == 0:
        yield [b""]
        return
    if n <= 6:
        # Every subset of the n-1 internal cut positions.
        for mask in range(1 << (n - 1)):
            cuts = [0]
            for i in range(n - 1):
                if mask & (1 << i):
                    cuts.append(i + 1)
            cuts.append(n)
            yield [blob[cuts[k]:cuts[k + 1]] for k in range(len(cuts) - 1)]
    else:
        r = rng or random.Random(0xC0FFEE)
        seen = set()
        # Always include the single-chunk and byte-at-a-time cases.
        candidates = [[blob], [bytes([x]) for x in blob]]
        for _ in range(24):
            ncuts = r.randint(1, min(n - 1, 8))
            cuts = sorted(r.sample(range(1, n), ncuts))
            bounds = [0] + cuts + [n]
            candidates.append(
                [blob[bounds[k]:bounds[k + 1]] for k in range(len(bounds) - 1)]
            )
        for chunks in candidates:
            key = tuple(len(c) for c in chunks)
            if key not in seen:
                seen.add(key)
                yield chunks


def feed_piecewise(decoder: "leb128.StreamDecoder", chunks):
    """Drive a decoder across chunks, concatenating per-chunk outputs."""
    values = []
    leftover = b""
    for chunk in chunks:
        vs, tail = decoder.feed(chunk)
        values.extend(vs)
        # A well-formed stream leaves no tail on a non-paused decoder.
        leftover = tail
    return values, leftover


def pad_empty_group(enc: bytes) -> bytes:
    """Append one empty (zero) high group to an already valid encoding.

    The original terminator becomes a continuation byte (its value payload is
    preserved, only the high bit is set), and a fresh zero terminator is
    appended. Because the added group contributes no value bits, the decoded
    number is unchanged; the sequence merely stops being canonical.
    """
    if not enc:
        raise ValueError("cannot pad an empty encoding")
    return enc[:-1] + bytes([enc[-1] | 0x80, 0x00])
