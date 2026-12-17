"""Independent traces of the two countdown routes."""
import unittest
from itertools import product

from research.general.counted.counted import NAMES, TRIT, prepare, replay


class Countdown(unittest.TestCase):
    def test_merge_same_material(self):
        for n in (0, 1, 2, 15, 40):
            left = prepare(n, False, 6, 1, 1)
            right = prepare(n, True, 14, 0, 0, extra=1 << 97)
            self.assertEqual((left.first, left.sync, left.stop, left.program),
                             (right.first, right.sync, right.stop, right.program))
            self.assertEqual(left.head - right.head, 652)
            self.assertEqual(right.interior - left.interior, 50)
            self.assertEqual((left.cells ^ right.cells) % (1 << (right.head-right.first)), 0)

    def test_all_tables(self):
        for n, route, g, a, b in product((0, 2), (0, 1), range(16), (0, 1), (0, 1)):
            spec, bits, registers, hits = replay(n, route, g, a, b, extra=2**83+g)
            expected = (g >> (a+2*b)) & 1
            self.assertEqual({v for _, _, v in bits}, {expected})
            self.assertIn((spec.sync, 1 + 110*len(spec.program), 1 if expected else route*2),
                          registers)
            self.assertEqual(bool(hits), bool(route and not expected))

    def test_every_function(self):
        for f, ops in TRIT.programs().items():
            for route, bit, start in ((0, 0, 0), (0, 1, 1), (1, 0, 2)):
                spec, _, registers, hits = replay(0, route, 6, bit, 0, ops, (0, 1))
                self.assertIn((spec.sync + 216*len(ops), 1+110*(len(spec.program)-len(ops)),
                               f[start]), registers)
                self.assertEqual(bool(hits), f[start] != 2)

    def test_intervention(self):
        for route in (0, 1):
            for k in range(1, 4 + 7*route):
                spec, bits, registers, hits = replay(3, route, 6, 0, 1, NAMES, (1,), change=k)
                self.assertEqual([v for _, _, v in bits], [1]*(k-1)+[0]*(spec.steps-k+1))
                self.assertIn((spec.sync, 1 + 110*len(spec.program), 2*route), registers)
                self.assertEqual(bool(hits), not route)

    def test_default_and_long(self):
        spec, _, reg, hits = replay(2, 1, 6, 1, 1)
        self.assertIn((684, 1101, 2), reg)
        self.assertEqual(hits, [2865, 2882, 2899])
        spec, _, _, hits = replay(32, 1, 6, 1, 1, change=17)
        self.assertEqual(hits, [])

    def test_invalid(self):
        for change in (0, 3, -1):
            with self.assertRaises(ValueError):
                replay(2, 0, 6, 0, 0, change=change)
        with self.assertRaises(ValueError):
            prepare(-1, 1, 0, 0, 0)
        with self.assertRaises(ValueError):
            prepare(1, 1, 0, 0, 0, ops=("unknown",))
