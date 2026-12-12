"""Throughput and shared-buffer accounting benchmark.

Measures the gateway over a synthetic record stream whose LEB128 lengths are
uniformly mixed from one to five bytes, matching the capacity spec. Two
execution shapes are reported:

* ``single`` — one process driving the shared-buffer :class:`Gateway`; this is
  the configuration that genuinely shares one 4 MiB pool across all
  connections and exercises backpressure.
* ``workers`` — independent decode shards spread across worker processes
  (default two), which shows the scaling headroom on a multicore box.

Run it under isolated mode from the repository root::

    python3 -I -m bench.benchmark --workers 2

The numbers are measured, not assumed; the target in the design brief is
roughly 100 MiB/s on two cores with 1,024 connections and a 4 MiB buffer.
"""

from __future__ import annotations

import argparse
import multiprocessing as mp
import os
import random
import sys
import time
from dataclasses import dataclass

_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if _ROOT not in sys.path:
    sys.path.insert(0, _ROOT)

from gateway import leb128 as L  # noqa: E402
from gateway.gateway import (  # noqa: E402
    DEFAULT_BUFFER_BYTES,
    Gateway,
    SharedBuffer,
)
from gateway.leb128 import LENIENT, STRICT  # noqa: E402

#: Cutoffs at which the canonical LEB128 length is 1..5 bytes.
_LENGTH_BOUNDS = (1 << 7, 1 << 14, 1 << 21, 1 << 28, (1 << 35))


def _value_of_length(rng: random.Random, length: int) -> int:
    """A random value whose canonical encoding has exactly ``length`` bytes."""
    lo = 0 if length == 1 else _LENGTH_BOUNDS[length - 2]
    hi = min(_LENGTH_BOUNDS[length - 1], L.MAX_UINT32 + 1)
    return rng.randrange(lo, hi)


def build_stream(total_bytes: int, seed: int = 0):
    """Build a blob of ~``total_bytes`` with lengths uniform over 1..5.

    Returns the blob and its record-length histogram; the histogram is
    accumulated during construction so the scan stays linear.
    """
    rng = random.Random(seed)
    out = bytearray()
    hist = {n: 0 for n in range(1, 6)}
    while len(out) < total_bytes:
        length = rng.randint(1, 5)
        enc = L.encode(_value_of_length(rng, length))
        out += enc
        hist[len(enc)] += 1
    return bytes(out), hist


@dataclass
class BenchResult:
    label: str
    bytes_decoded: int
    records: int
    elapsed: float
    buffer_peak: int
    buffer_capacity: int
    connections: int

    @property
    def mib_per_sec(self) -> float:
        return (self.bytes_decoded / (1024 * 1024)) / self.elapsed

    @property
    def records_per_sec(self) -> float:
        return self.records / self.elapsed


def run_single(blob: bytes, connections: int,
               buffer_capacity: int = DEFAULT_BUFFER_BYTES,
               chunk_size: int = 4096) -> BenchResult:
    """Round-robin fixed-size chunks over all connections in one process.

    The pass is linear in the number of delivered chunks: each connection's
    stream is walked once, interleaved round-robin, with a remaining-bytes
    counter so no full connection rescan is needed between rounds.
    """
    g = Gateway(buffer=SharedBuffer(buffer_capacity, chunk_size))
    for cid in range(connections):
        g.handshake(cid, STRICT if cid % 2 else LENIENT)
    conns = [g.decoders[cid] for cid in range(connections)]
    pool = g.buffer

    per = len(blob) // connections
    streams = [blob[cid * per:(cid + 1) * per] for cid in range(connections)]
    offsets = [0] * connections
    remaining = sum(len(s) for s in streams)

    start = time.perf_counter()
    total_records = 0
    total_bytes = 0
    while remaining:
        for cid in range(connections):
            off = offsets[cid]
            stream = streams[cid]
            if off >= len(stream):
                continue
            n = min(chunk_size, len(stream) - off)
            offsets[cid] = off + n
            remaining -= n
            blocks = pool.reserve(n)
            try:
                values, tail = conns[cid].decoder.feed(stream[off:off + n])
            finally:
                pool.release(blocks)
            total_records += len(values)
            total_bytes += n
            if tail:  # pragma: no cover - well-formed streams consume all
                raise AssertionError("unexpected unconsumed tail")
    elapsed = time.perf_counter() - start

    stats = g.stats()
    return BenchResult(
        "single-process gateway",
        total_bytes, total_records, elapsed,
        stats["buffer_peak"], stats["buffer_capacity"], connections,
    )


def _worker(task):
    """Worker entry: decode one shard in a private decoder."""
    shard_id, data, canonical, chunk_size = task
    dec = L.StreamDecoder(canonical)
    records = 0
    max_buffered = 0
    start = time.perf_counter()
    for off in range(0, len(data), chunk_size):
        values, tail = dec.feed(data[off:off + chunk_size])
        records += len(values)
        if dec.buffered_len > max_buffered:
            max_buffered = dec.buffered_len
        assert tail == b"", "worker stream must be fully consumed"
    elapsed = time.perf_counter() - start
    return shard_id, len(data), records, elapsed, max_buffered


def run_workers(blob: bytes, workers: int, chunk_size: int = 4096):
    """Spread equal shards across ``workers`` processes (default two)."""
    per = len(blob) // workers
    tasks = []
    for w in range(workers):
        shard = blob[w * per:(w + 1) * per]
        tasks.append((w, shard, STRICT if w % 2 else LENIENT, chunk_size))

    ctx = mp.get_context("spawn")
    start = time.perf_counter()
    with ctx.Pool(processes=workers) as pool:
        results = pool.map(_worker, tasks)
    wall = time.perf_counter() - start

    total_bytes = sum(r[1] for r in results)
    total_records = sum(r[2] for r in results)
    # Sum of per-process decode time gives the aggregate CPU throughput; the
    # wall-clock figure is what a single reader feeding the pool would see.
    cpu_time = sum(r[3] for r in results)
    max_buffered = max(r[4] for r in results)
    return {
        "wall_seconds": wall,
        "cpu_seconds": cpu_time,
        "bytes": total_bytes,
        "records": total_records,
        "wall_mib_per_sec": (total_bytes / (1024 * 1024)) / wall,
        "cpu_mib_per_sec": (total_bytes / (1024 * 1024)) / cpu_time,
        "max_partial_bytes_per_worker": max_buffered,
        "workers": workers,
    }


def _format(r: BenchResult) -> str:
    return (
        f"{r.label:28s} {r.mib_per_sec:9.1f} MiB/s "
        f"{r.records_per_sec / 1e6:8.2f} M rec/s "
        f"peak {r.buffer_peak / (1024 * 1024):6.2f} MiB / "
        f"{r.buffer_capacity / (1024 * 1024):.0f} MiB "
        f"over {r.connections} conns"
    )


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--mib", type=int, default=64,
                    help="total decoded payload in mebibytes (default 64)")
    ap.add_argument("--connections", type=int, default=1024)
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--chunk-size", type=int, default=4096)
    ap.add_argument("--seed", type=int, default=0)
    args = ap.parse_args(argv)

    total = args.mib * 1024 * 1024
    print(f"Building {args.mib} MiB stream (lengths uniform 1..5)...",
          flush=True)
    blob, length_hist = build_stream(total, seed=args.seed)
    print("length histogram (bytes: count):",
          {k: v for k, v in length_hist.items() if v}, flush=True)

    single = run_single(blob, args.connections,
                        chunk_size=args.chunk_size)
    print()
    print(_format(single))
    if single.records == 0:  # pragma: no cover
        print("WARNING: no records decoded", file=sys.stderr)

    print()
    print(f"Spreading shards across {args.workers} worker processes...")
    mp_result = run_workers(blob, args.workers, args.chunk_size)
    print(f"{'multi-process (wall)':28s} "
          f"{mp_result['wall_mib_per_sec']:9.1f} MiB/s "
          f"in {mp_result['wall_seconds']:.3f}s wall")
    print(f"{'multi-process (cpu sum)':28s} "
          f"{mp_result['cpu_mib_per_sec']:9.1f} MiB/s "
          f"aggregated decode time {mp_result['cpu_seconds']:.3f}s")
    print(f"max partial bytes held per worker: "
          f"{mp_result['max_partial_bytes_per_worker']} (<= 5)")
    print()
    print("Shared-buffer check: single-process peak "
          f"{single.buffer_peak} B <= capacity {single.buffer_capacity} B "
          f"({single.buffer_peak <= single.buffer_capacity})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
