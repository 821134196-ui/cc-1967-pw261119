"""Gateway behaviour: frozen dialects, pause, isolation and buffer budget."""

import random
import unittest

from tests._bootstrap import all_splits
from gateway import leb128 as L
from gateway.gateway import (
    DEFAULT_BUFFER_BYTES,
    BufferFull,
    Gateway,
    SharedBuffer,
)
from gateway.leb128 import LENIENT, STRICT


class DialectFreezeTests(unittest.TestCase):
    def test_handshake_freezes_dialect(self):
        g = Gateway()
        g.handshake(0, STRICT)
        self.assertIs(g.dialect(0), STRICT)
        with self.assertRaises(ValueError):
            g.handshake(0, LENIENT)
        self.assertIs(g.dialect(0), STRICT)


class PauseTests(unittest.TestCase):
    def test_pause_refuses_bytes_and_neighbours_continue(self):
        g = Gateway()
        g.handshake(1, STRICT)
        g.handshake(2, STRICT)
        g.pause(1)
        blob = L.encode(7) + L.encode(8)

        d1 = g.deliver(1, blob)
        self.assertTrue(d1.paused)
        self.assertEqual(d1.values, [])
        self.assertEqual(d1.tail, blob)
        self.assertTrue(g.is_paused(1))

        d2 = g.deliver(2, blob)
        self.assertEqual(d2.values, [7, 8])
        self.assertEqual(d2.tail, b"")

        g.resume(1)
        d1b = g.deliver(1, blob)
        self.assertFalse(d1b.paused)
        self.assertEqual(d1b.values, [7, 8])


class FaultIsolationTests(unittest.TestCase):
    def test_bad_connection_is_isolated(self):
        g = Gateway()
        for cid in range(4):
            g.handshake(cid, STRICT)
        bad_blob = b"\x80\x00"          # non-canonical zero under strict
        good_blob = L.encode(42)

        broken = g.deliver(1, bad_blob)
        self.assertTrue(broken.broken)
        self.assertEqual(broken.values, [])
        self.assertTrue(g.is_broken(1))

        again = g.deliver(1, good_blob)
        self.assertTrue(again.broken)
        self.assertEqual(again.tail, good_blob)

        for cid in (0, 2, 3):
            d = g.deliver(cid, good_blob)
            self.assertFalse(d.broken)
            self.assertEqual(d.values, [42])
            d2 = g.deliver(cid, good_blob)
            self.assertEqual(d2.values, [42])

        stats = g.stats()
        self.assertEqual(stats["broken"], 1)
        self.assertEqual(stats["failures"], 1)
        self.assertEqual(stats["delivered"], 6)


class ChunkingInvarianceTests(unittest.TestCase):
    def test_chunking_invariance_through_gateway(self):
        rng = random.Random(21)
        blob = b"".join(L.encode(rng.randint(0, L.MAX_UINT32))
                        for _ in range(10))
        expected = L.decode_all(LENIENT, blob)
        for chunks in all_splits(blob, rng):
            g = Gateway()
            g.handshake(0, LENIENT)
            got = []
            for ch in chunks:
                d = g.deliver(0, ch)
                got.extend(d.values)
                self.assertEqual(d.tail, b"")
            self.assertEqual(got, expected)

    def test_partial_record_retained_across_deliveries(self):
        g = Gateway()
        g.handshake(0, STRICT)
        enc = L.encode(300)            # two bytes
        first = g.deliver(0, enc[:1])
        self.assertEqual(first.values, [])
        self.assertEqual(g.decoders[0].partial_bytes, 1)
        second = g.deliver(0, enc[1:])
        self.assertEqual(second.values, [300])
        self.assertEqual(g.decoders[0].partial_bytes, 0)


class SharedBufferTests(unittest.TestCase):
    def test_enforces_capacity(self):
        buf = SharedBuffer(capacity=4096, block_size=4096)
        blocks = buf.reserve(4096)
        self.assertEqual(buf.inflight, 4096)
        with self.assertRaises(BufferFull):
            buf.reserve(1)
        buf.release(blocks)
        self.assertEqual(buf.inflight, 0)
        self.assertEqual(buf.peak, 4096)

    def test_1024_connections_share_four_mibibytes(self):
        g = Gateway(buffer=SharedBuffer(DEFAULT_BUFFER_BYTES, 4096))
        for cid in range(1024):
            g.handshake(cid, LENIENT)
        self.assertEqual(g.connection_count, 1024)
        # Each connection parks one continuation byte (a partial record).
        for cid in range(1024):
            g.deliver(cid, b"\x80")
        stats = g.stats()
        self.assertLessEqual(stats["partial_bytes"], 1024 * L.MAX_BYTES)
        self.assertEqual(stats["partial_bytes"], 1024)
        self.assertLessEqual(stats["buffer_peak"], DEFAULT_BUFFER_BYTES)
        # A lenient terminator with an empty (zero) high group decodes to 0.
        for cid in range(1024):
            d = g.deliver(cid, b"\x00")
            self.assertEqual(d.values, [0])
        self.assertEqual(g.stats()["delivered"], 1024)


if __name__ == "__main__":
    unittest.main()
