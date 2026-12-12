"""Codec property tests: round-trips, tail preservation and the ceilings."""

import random
import unittest

from tests._bootstrap import all_splits, feed_piecewise, pad_empty_group
from gateway import leb128 as L
from gateway.leb128 import LENIENT, STRICT


class CodecTests(unittest.TestCase):
    def test_zero_is_single_byte(self):
        self.assertEqual(L.encode(0), b"\x00")
        d = L.decode_one(STRICT, b"\x00\xab\xcd")
        self.assertEqual(d.value, 0)
        self.assertEqual(d.rest, b"\xab\xcd")

    def test_canonical_roundtrip_all_strict_values(self):
        rng = random.Random(1)
        for _ in range(20000):
            v = rng.randint(0, L.MAX_UINT32)
            enc = L.encode(v)
            self.assertLessEqual(len(enc), L.MAX_BYTES)
            d = L.decode_one(STRICT, enc + b"tail")
            self.assertEqual(d.value, v)
            self.assertEqual(d.rest, b"tail")  # unconsumed suffix preserved

    def test_strict_rejects_non_canonical_zero_groups(self):
        bad = b"\x80\x00"  # 0 with an empty high group
        with self.assertRaises(L.NonCanonical) as cm:
            L.decode_one(STRICT, bad)
        self.assertEqual(cm.exception.offset, 1)
        # The lenient decoder reads it as zero.
        self.assertEqual(L.decode_one(LENIENT, bad).value, 0)

    def test_lenient_tolerates_empty_high_groups(self):
        rng = random.Random(2)
        for _ in range(5000):
            v = rng.randint(0, L.MAX_UINT32)
            base = L.encode(v)
            if len(base) >= L.MAX_BYTES:
                continue  # no room to pad without crossing the five-byte cap
            padded = pad_empty_group(base)
            self.assertEqual(L.decode_one(LENIENT, padded).value, v)
            with self.assertRaises(L.NonCanonical):
                L.decode_one(STRICT, padded)

    def test_lenient_reencode_is_shortest(self):
        rng = random.Random(3)
        for _ in range(5000):
            v = rng.randint(0, L.MAX_UINT32)
            base = L.encode(v)
            if len(base) >= L.MAX_BYTES:
                continue
            padded = pad_empty_group(base)
            got = L.decode_one(LENIENT, padded).value
            self.assertEqual(L.encode(got), base)

    def test_five_byte_ceiling_enforced_by_both(self):
        six = b"\x80\x80\x80\x80\x80\x00"  # five continuations -> six bytes
        for canon in (STRICT, LENIENT):
            with self.assertRaises(L.TooManyBytes):
                L.decode_one(canon, six)

    def test_fifth_byte_overflow_rejected(self):
        overflow = b"\xff\xff\xff\xff\x10"  # > 2^32-1
        for canon in (STRICT, LENIENT):
            with self.assertRaises(L.Overflow) as cm:
                L.decode_one(canon, overflow)
            self.assertEqual(cm.exception.offset, 4)

    def test_max_uint32_round_trips_in_five_bytes(self):
        enc = L.encode(L.MAX_UINT32)
        self.assertEqual(len(enc), 5)
        for canon in (STRICT, LENIENT):
            self.assertEqual(L.decode_one(canon, enc).value, L.MAX_UINT32)

    def test_streaming_matches_reference_every_chunking(self):
        rng = random.Random(4)
        for canon in (STRICT, LENIENT):
            for _ in range(400):
                nrec = rng.randint(1, 6)
                blob = b"".join(L.encode(rng.randint(0, L.MAX_UINT32))
                                for _ in range(nrec))
                expected = L.decode_all(canon, blob)
                for chunks in all_splits(blob, rng):
                    dec = L.StreamDecoder(canon)
                    values, tail = feed_piecewise(dec, chunks)
                    self.assertEqual(tail, b"")
                    self.assertEqual(values, expected)

    def test_streaming_holds_at_most_five_buffered(self):
        dec = L.StreamDecoder(LENIENT)
        for b in (0x80, 0x80, 0x80, 0x80):
            values, tail = dec.feed(bytes([b]))
            self.assertEqual(values, [])
            self.assertEqual(tail, b"")
            self.assertLessEqual(dec.buffered_len, L.MAX_BYTES)
        self.assertEqual(dec.buffered_len, 4)
        values, _ = dec.feed(b"\x00")
        self.assertEqual(values, [0])
        self.assertEqual(dec.buffered_len, 0)

    def test_optimized_feed_matches_step_state_machine(self):
        # The inlined `feed` hot loop must stay branch-for-branch equivalent
        # to the documented per-byte `_step` state machine, including errors.
        rng = random.Random(6)
        samples = [
            L.encode(rng.randint(0, L.MAX_UINT32)) for _ in range(500)
        ] + [b"\x80\x00", b"\xff\xff\xff\xff\x10",
             b"\x80\x80\x80\x80\x80\x00", b"\x80\x80\x00"]
        for canon in (STRICT, LENIENT):
            for blob in samples:
                ref = L.StreamDecoder(canon)       # via optimized feed
                fast_vals, fast_tail = ref.feed(blob)

                slow = L.StreamDecoder(canon)      # via one-byte _step
                slow_vals = []
                slow_rejected = False
                for byte in blob:
                    r = slow._step(byte)
                    if r.kind is L._Step.CONT:
                        continue
                    if r.kind is L._Step.COMPLETE:
                        slow_vals.append(r.value)
                    else:  # REJECT or REFUSE -> the record aborts here
                        slow_rejected = r.kind is L._Step.REJECT
                        break

                self.assertEqual(fast_vals, slow_vals)
                self.assertEqual(ref.broken, slow_rejected)
                if not slow_rejected:
                    # On rejection `feed` resets the buffer while the pure
                    # `_step` transition leaves it; compare only on success.
                    self.assertEqual(ref.buffered_len, slow.buffered_len)
                # A broken decoder leaves an unconsumed tail; a clean one
                # does not. Exact tail offsets are covered in the edge tests.
                if slow_rejected:
                    self.assertTrue(len(fast_tail) >= 1)
                else:
                    self.assertEqual(fast_tail, b"")


if __name__ == "__main__":
    unittest.main()
