# Telemetry gateway

Two generations of a telemetry gateway share one physical access link. Both
count in **LEB128-encoded UInt32** values — seven payload bits per byte, low
group first, a continuation bit on every byte but the last — but they disagree
on how strict the framing is:

- The **new (strict) gateway** accepts only the shortest, canonical encoding:
  no redundant empty high groups, and a fifth byte only when it carries value
  bits.
- The **old (lenient) gateway** can read numbers padded with empty high
  groups, but still refuses anything longer than five bytes or wider than 32
  bits.

This repository contains a formally specified Lean reference and streaming
interface, and a Python runtime that implements the same semantics for 1,024
multiplexed connections over a single 4 MiB decode buffer.

## What is guaranteed

The design brief makes five concrete claims. Each is either proved in Lean or
enforced and tested in the runtime.

| Claim | Where it lives |
| --- | --- |
| A successful decode always returns the unconsumed tail | Lean `loop_preserves_tail`, `decode_preserves_tail`; Python `Decoded.rest` |
| Strict re-encoding is byte-for-byte identical | Lean `strict_roundtrip`, `strict_reencode_bytes` |
| Lenient re-encoding yields the shortest form of the same value | Lean `lenient_reencode_shortest`; `tests/test_codec.py` |
| A version switch cannot change a half-received counter | dialect frozen at handshake; Lean `step_canonical`, `feed_canonical` |
| Pause, fault isolation, shared-buffer bound and throughput | `gateway/gateway.py`, `tests/test_gateway.py`, `bench/` |

### The handshake lock

A connection's dialect is decided by its handshake and is immutable for the
connection's lifetime. If a record is half received when the deployment
switches versions, the in-flight bytes keep decoding under the *old* dialect
until the record terminates; only the next record, opened after a fresh
handshake, follows the new rules. In Lean this is the fact that `step`,
`feedChunk`, `pause` and `resume` all preserve `ConnState.canonical`. In
Python there is simply no mutator for `StreamDecoder.canonical`, and
re-handshaking an id raises.

## Repository layout

```
lean/
  Telemetry/
    LEB128.lean       whole-input reference: strict & lenient decode,
                      canonical encode, 21 theorems about both
    Incremental.lean  per-connection streaming state machine, its invariant,
                      and an equivalence proof against the whole-input reference
  Main.lean           small executable demo
gateway/
  leb128.py           direct port of the Lean codecs + StreamDecoder
  gateway.py          multiplexing Gateway, SharedBuffer, pause & isolation
tests/                unittest suite (run under python3 -I)
bench/benchmark.py    throughput and buffer-accounting benchmark
run_tests.py          isolated-mode test runner
```

## Lean proofs

`Telemetry/LEB128.lean` defines the shared recursive engine `decodeLoop`
parameterised by a `canonical : Bool`, plus the canonical encoder. It proves,
among other things:

- tail preservation on every successful decode;
- strict round-trip and byte-exact re-encoding;
- that lenient inputs decode in range and re-encode to the shortest
  representation;
- the five-byte ceiling (`reject_five_continuations`) and fifth-byte overflow
  (`reject_overflow_fifth_byte`, `guard_at_28`);
- uniqueness of a value's encoding (`loop_unique`, `strict_zero_unique`).

`Telemetry/Incremental.lean` defines the byte-at-a-time state machine that a
real connection drives. Its invariant `Inv` states that at most `maxBytes`
bytes are buffered and `shift = groupBits * buffered.length`; `step_inv` and
`feed_inv` prove every transition keeps it. The headline theorem is
`feed_loop_equiv` (with the top-level wrapper `feed_record`): whenever the
whole-input reference consumes an entire record, folding those same bytes
through the state machine from any matching running state emits exactly that
value and resets the connection. Because `feedChunk` is a fold, the result is
independent of how the bytes are split into chunks.

Build and check:

```sh
cd lean
lake build
```

## Python runtime

`StreamDecoder` mirrors the Lean state machine branch for branch (pause →
refuse; terminator → canonical then overflow guards; continuation → five-byte
ceiling then accumulate). `Gateway` holds one `SharedBuffer` and one decoder
per connection.

- **Pause** — a paused decoder refuses without consuming, so the whole chunk
  comes back as `tail`; neighbouring connections are untouched.
- **Fault isolation** — a malformed record marks only that decoder `broken`,
  leaves the offending byte and everything after it unconsumed, and every
  other connection keeps delivering.
- **Shared buffer** — incoming chunks reserve fixed-size blocks for the
  duration of a decode and release them immediately; over-capacity admission
  raises `BufferFull` (backpressure) rather than overshooting. Partial records
  retain at most five bytes each (1024 × 5 = 5 KiB against the 4 MiB pool),
  tracked as `partial_bytes`.

### Tests

The suite is standard-library only and runs in isolated mode so no ambient
module can be imported:

```sh
python3 -I run_tests.py
```

The three spec-mandated edge cases each run across many chunkings and both
dialects in `tests/test_edge_cases.py`:

1. **block-boundary version switch** — a non-canonical record straddling a
   boundary finishes lenient on the old decoder while a freshly handshaken
   strict decoder rejects the same bytes;
2. **fifth-byte overflow** — `ff ff ff ff 10` rejects on both dialects under
   every partition, without corrupting a following record;
3. **all-zero-payload long encodings** — one to five zero-padded bytes decode
   to zero leniently, only the single-byte `00` is canonical, and six bytes
   cross the ceiling even leniently.

### Benchmark

```sh
python3 -I bench/benchmark.py --mib 32 --connections 1024 --workers 2
```

It builds a stream whose record lengths are uniform over 1–5 bytes, runs it
through the single-process shared-buffer gateway, then across worker
processes, and reports MiB/s, record rate and the buffer high-water mark.

A representative run on this host (CPython 3.11, 12 logical CPUs), 32 MiB of
uniform 1–5-byte records over 1,024 connections:

```
single-process gateway             8.5 MiB/s     2.99 M rec/s peak   0.00 MiB / 4 MiB over 1024 conns
multi-process (wall)              14.9 MiB/s in 2.144s wall (2 workers)
multi-process (cpu sum)            8.3 MiB/s aggregated decode time
max partial bytes held per worker: 4 (<= 5)
Shared-buffer check: single-process peak 4096 B <= capacity 4194304 B (True)
```

#### On the 100 MiB/s target

The brief asks for ~100 MiB/s on two cores. That number is **not reached by
this portable, standard-library-only CPython runtime**, and the gap is a
language-implementation limit rather than an algorithmic one: every wire byte
costs a CPython interpreter dispatch plus arbitrary-precision integer work,
which caps a single decoder at roughly 8–9 MiB/s per core. I tried the
obvious mitigations and measured each rather than assume:

- inlining the per-byte `step` into one loop and replacing per-byte
  `bytearray.append` with an integer length took the decoder from 1.6 to
  ~8.6 MiB/s (about a 5× gain, now the tight realistic CPython ceiling);
- C-level terminator framing with `re.finditer`/`re.split` frames quickly in
  isolation (23 MiB/s) but re-entering a Python loop per record makes the
  end-to-end decoder slower, not faster;
- process fan-out scales sub-linearly here because `spawn`/pickle setup and
  inter-process copies rival the decode time; more than two workers regressed.

Hitting 100 MiB/s on two cores therefore needs the byte loop in compiled form
— the same logic as `StreamDecoder.feed` compiled with Cython/`mypyc`, a small
C/Rust extension, or a JIT such as PyPy — with the Lean module remaining the
specification of what that native path must do. The structural properties the
brief ties to throughput *are* met independently of raw speed: the shared
pool never exceeds 4 MiB, partial records hold at most five bytes each,
backpressure is applied rather than overshooting, and the result is identical
under every chunking (the equivalence proved in `feed_loop_equiv`).

