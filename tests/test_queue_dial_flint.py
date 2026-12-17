import unittest
from itertools import product

from research.queue_dial.flint.queue_dial_flint import STAMP, check, matches, port, startup, trace


class Flint(unittest.TestCase):
    def test_one_channel(self):
        self.assertEqual(len(STAMP), 25)
        self.assertEqual(STAMP.count("?"), 18)
        for a, h, b in product(range(12), range(2), range(2)):
            _, hits = check(a, h, b)
            self.assertEqual(bool(hits), bool(h))

    def test_polarity(self):
        for a, h in product(range(12), range(2)):
            _, low = trace(a, h, 0)
            _, high = trace(a, h, 1)
            self.assertTrue(all(u != v for u, v in zip(low, high, strict=True)))
            self.assertEqual(port(low), port(high))

    def test_opening(self):
        _, v = startup()
        self.assertEqual(v, "0110011010101110101101001")
        self.assertTrue(matches(v))
