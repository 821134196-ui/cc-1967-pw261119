"""The three spec-mandated edge cases, checked across delivery arrangements.

Each case is driven through several chunkings and read/delivery orderings so
that "different read-in and delivery arrangements give the same result" is
verified rather than assumed.
"""

import random
import unittest

from tests._bootstrap import all_splits, feed_piecewise
from gateway import leb128 as L
from gateway.leb128 import LENIENT, STRICT


class BlockBoundarySwitchTests(unittest.TestCase):
    """Edge case 1: a version switch at a block boundary must not change the
    meaning of a counter whose bytes straddle the boundary."""

    def setUp(self):
        self.rng = random.Random(11)
        self.value = 1
        self.canonical_bytes = L.encode(self.value)   # b'\x01'
        self.padded = b"\x81\x80\x00"                  # 1, empty group, term.
        self.assertEqual(L.decode_one(LENIENT, self.padded).value, self.value)
        with self.assertRaises(L.NonCanonical):
            L.decode_one(STRICT, self.padded)

    def test_half_received_counter_finishes_under_old_dialect(self):
        for chunks in all_splits(self.padded, self.rng):
            old = L.StreamDecoder(LENIENT)
            values, tail = feed_piecewise(old, chunks)
            self.assertEqual(tail, b"")
            self.assertEqual(values, [self.value])
            # The dialect flag never changed on the in-flight decoder.
            self.assertIs(old.canonical, LENIENT)
            # A strict decoder opened after the switch rejects the same bytes.
            new = L.StreamDecoder(STRICT)
            vs, _ = new.feed(self.padded)
            self.assertEqual(vs, [])
            self.assertTrue(new.broken)

    def test_post_switch_record_is_decoded_strictly(self):
        old = L.StreamDecoder(LENIENT)
        old.feed(self.padded[:2])                  # half of the old record
        new = L.StreamDecoder(STRICT)             # handshake after boundary
        old_vals, _ = old.feed(self.padded[2:])   # old record finishes lenient
        new_vals, _ = new.feed(self.canonical_bytes)
        self.assertEqual(old_vals, [self.value])
        self.assertEqual(new_vals, [self.value])

    def test_buffered_state_cannot_be_altered_by_a_switch(self):
        dec = L.StreamDecoder(LENIENT)
        dec.feed(self.padded[:2])
        snapshot = (dec.acc, dec.shift, dec.buffered_len, dec.canonical)
        dec.feed(self.padded[2:])
        self.assertIs(snapshot[3], LENIENT)
        self.assertEqual(snapshot[2], 2)
        self.assertFalse(hasattr(dec, "set_canonical"))


class FifthByteOverflowTests(unittest.TestCase):
    """Edge case 2: the fifth byte overflows 32 bits."""

    def setUp(self):
        self.overflow = b"\xff\xff\xff\xff\x10"

    def test_overflow_every_chunking(self):
        for canon in (STRICT, LENIENT):
            for chunks in all_splits(self.overflow):
                dec = L.StreamDecoder(canon)
                values, tail = feed_piecewise(dec, chunks)
                self.assertEqual(values, [])
                self.assertTrue(dec.broken)
                # The offending terminator is never consumed.
                self.assertGreaterEqual(len(tail), 1)
                self.assertEqual(tail[-1:], self.overflow[-1:])

    def test_overflow_does_not_corrupt_following_record(self):
        good = L.encode(12345)
        bad = L.StreamDecoder(STRICT)
        bad.feed(self.overflow)
        vs, tail = bad.feed(good)
        self.assertEqual(vs, [])
        self.assertTrue(bad.broken)
        self.assertEqual(tail, good)
        healthy = L.StreamDecoder(STRICT)
        vs, _ = healthy.feed(good)
        self.assertEqual(vs, [12345])


class AllZeroLongEncodingTests(unittest.TestCase):
    """Edge case 3: long encodings whose payload is all zero."""

    def test_all_zero_lengths_whole_input(self):
        for length in range(1, 6):
            record = b"\x80" * (length - 1) + b"\x00"
            self.assertEqual(L.decode_one(LENIENT, record).value, 0)
            if length == 1:
                self.assertEqual(L.decode_one(STRICT, record).value, 0)
            else:
                with self.assertRaises(L.NonCanonical):
                    L.decode_one(STRICT, record)

    def test_every_chunking_and_dialect(self):
        rng = random.Random(13)
        for length in range(1, 6):
            record = b"\x80" * (length - 1) + b"\x00"
            for chunks in all_splits(record, rng):
                dec = L.StreamDecoder(LENIENT)
                values, tail = feed_piecewise(dec, chunks)
                self.assertEqual(tail, b"")
                self.assertEqual(values, [0])
                sdec = L.StreamDecoder(STRICT)
                svals, stail = feed_piecewise(sdec, chunks)
                if length == 1:
                    self.assertEqual(svals, [0])
                    self.assertEqual(stail, b"")
                else:
                    self.assertEqual(svals, [])
                    self.assertTrue(sdec.broken)

    def test_six_zero_bytes_crosses_ceiling_even_lenient(self):
        record = b"\x80\x80\x80\x80\x80\x00"
        for canon in (STRICT, LENIENT):
            dec = L.StreamDecoder(canon)
            values, _ = dec.feed(record)
            self.assertEqual(values, [])
            self.assertTrue(dec.broken)


if __name__ == "__main__":
    unittest.main()
