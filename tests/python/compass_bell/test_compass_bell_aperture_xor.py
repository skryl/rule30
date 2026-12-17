from itertools import product
from unittest import TestCase

from research.compass_bell.xor.compass_bell_aperture_xor import Pair, encode, parse, program, replay
from research.watch.program.watch_program import plan


class TestBellApertureXor(TestCase):
    def test_every_pair(self):
        for a, b in product(range(2), repeat=2):
            pairs = [Pair(1, 1, 4), Pair(0, 0, 7), Pair(a, b, 5), Pair(0, 1, 4)]
            r = replay(pairs, "python")
            self.assertEqual(r.first, 1501 if a != b else 1901)
            self.assertEqual(r.readings[2].meet, 1500-4*b)
            self.assertEqual(r.readings[2].output, a ^ b)
            self.assertEqual(len(plan(program(pairs))), 2060)

    def test_full(self):
        pairs = [parse(s) for s in ("11,6", "11,4", "00,9", "10,8")]
        x, y = replay(pairs), replay(pairs, "python", full=True)
        self.assertEqual((x.readings, x.first), (y.readings, y.first))
        self.assertEqual(x.first, 2601)
        row = encode(pairs)
        self.assertEqual(row.start, 1-155*(270+6))
        self.assertEqual(len(row.left), 155)

    def test_never(self):
        self.assertIsNone(replay([]).first)
        pairs = [Pair(i % 2, i % 2, 4+i % 3) for i in range(8)]
        r = replay(pairs)
        self.assertIsNone(r.first)
        self.assertEqual(len(r.readings), 8)

    def test_reject(self):
        for p in ((0, 1, 3), (1, 2, 4), (-1, 1, 8)):
            with self.assertRaises(ValueError):
                program([p])
