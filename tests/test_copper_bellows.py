from itertools import product
from unittest import TestCase

from research.copper.bellows.copper_bellows import replay, reports, slopes


class TestBellows(TestCase):
    def test_station(self):
        for n, bit, tail in product((0, 1, 4), (0, 1), ("0", "1", "01101")):
            _, d, positive = replay(n, bit, 14, tail)
            self.assertEqual(positive[:1], (d-12,) if bit else ())
            if bit:
                self.assertTrue(any(2*d <= t and t+13 < 4*d for t in positive))

    def test_reference(self):
        for bit in (0, 1):
            self.assertEqual(replay(1, bit, 3, "11001", "python")[1:],
                             replay(1, bit, 3, "11001")[1:])

    def test_pair(self):
        self.assertEqual(reports(["00"]*14), ())
        for change in ("01", "10", "11"):
            self.assertEqual(reports(["00"]*13+[change]), (0,))

    def test_high_pops(self):
        expected = tuple((40*k+i, r) for k in range(4)
                         for i, r in ((0, 11), (10, 8), (20, 12), (34, 7)))
        for payload in ("0", "1", "000011101", "10"*100):
            self.assertEqual(slopes(payload, 4), expected)
