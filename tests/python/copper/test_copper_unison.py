from itertools import product
from unittest import TestCase

from research.copper.chant.copper_chant import relay
from research.copper.unison.copper_unison import check, cut
from research.track.beacon.track_beacon import distance, walk


class TestUnison(TestCase):
    def test_productive(self):
        for p, n in product(("", "010", "1"*21, "010110"*65), (0, 1, 5, 13)):
            self.assertTrue(check(p, n, 1))
            self.assertFalse(check(p, n, 0))

    def test_raw_edge(self):
        # Small physical moving taps using the same bisection as the theorem.
        for k in range(4, 16):
            rank = k+1
            position = distance(rank)
            def bit(t):
                return walk(3, t) >> position & 1
            start = 13 if not bit(13) else 13+(1 << rank)
            result = cut(bit, k-4, start)
            self.assertTrue(start <= result < start+(1 << rank))
            self.assertEqual((bit(result), bit(result+32)), (0, 1))

    def test_plate(self):
        for b, tail in product((0, 1), ("0011", "1011111", "1")):
            self.assertEqual(relay(7, b, tail)[1], 976 if b else None)
