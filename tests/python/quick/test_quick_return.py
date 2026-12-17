from research import REPO_ROOT
import re
from itertools import product
from pathlib import Path
import unittest

from research.quick.study_return import quick_return as qr


class Returns(unittest.TestCase):
    def test_layout(self):
        for g, h in product(range(16), repeat=2):
            base = qr.seed(g, h, 0, 0)
            self.assertEqual((base.left, base.right, base.start), ("1011111", "0", -7))
            self.assertTrue(0 <= qr.PROGRAMS[g+16*h] < 1 << 23)
            for a, b in product(range(2), repeat=2):
                row = qr.seed(g, h, a, b)
                self.assertEqual(len(row.data), 56)
                for i in range(-7, 49):
                    self.assertEqual(row[i], a if i == 2 else b if i == 8 else base[i])

    def test_lean_programs(self):
        path = REPO_ROOT / "Rule30/QuickPairData.lean"
        codes = re.findall(r"=> 0x([0-9a-f]{96})", path.read_text())
        self.assertEqual(len(codes), 16)
        self.assertEqual(tuple((int(s, 16) >> (24*g)) & 0xffffff
                               for s in codes for g in range(16)), qr.PROGRAMS)

    def test_replay(self):
        for g, h in [(0, 0), (6, 8), (7, 1), (10, 12), (15, 15)]:
            for a, b, v in product(range(2), repeat=3):
                _, events = qr.replay(g, h, a, b, replace=v)
                self.assertEqual(events[0].stored, v)
                self.assertEqual(events[1].data, 1-(a & v))
                self.assertTrue(all(8 <= t.tick-s.tick <= 136 for s, t in zip(events, events[1:])))

    def test_search(self):
        stop = 4096
        expected = {(k % 16, k // 16): p for k, p in enumerate(qr.PROGRAMS) if p < stop}
        self.assertGreater(len(expected), 0)
        for backend in ["scalar", "auto"]:
            self.assertEqual(qr.search(backend, stop)[1], expected)

    def test_invalid(self):
        for case in ((16, 1, 0, 1), (0, -1, 1, 1), (2, 2, 0, -1)):
            self.assertRaises(ValueError, qr.seed, *case)
        self.assertRaises(ValueError, qr.replay, 1, 2, 0, 1, replace=2)
