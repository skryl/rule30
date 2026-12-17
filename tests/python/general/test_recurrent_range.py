from itertools import product
import unittest

from research.general.recurrent_range import recurrent_range as rr
from research.general.rule30.rule30 import Row


class RecurrentRangeTests(unittest.TestCase):
    def test_literal_inputs(self):
        zero = rr.start(0, 0)
        for a, b in product(range(2), repeat=2):
            row = rr.start(a, b)
            self.assertEqual((row[rr.MODE], row[rr.DATA]), (a, b))
            self.assertEqual((row.start, row.left, row.right), (-272, rr.LEFT, "0"))
            self.assertEqual(len(row.data), len(rr.DOCK) + rr.SIZE)
            changed = [j for j in range(row.start, rr.SIZE) if row[j] != zero[j]]
            self.assertEqual(changed, [i for i in (rr.MODE, rr.DATA) if row[i]])

    def test_raw_cones(self):
        for a, b in product(range(2), repeat=2):
            for k, v in enumerate(rr.replay(rr.start(a, b), 7)):
                self.assertEqual((v.tick, v.origin), (30368+208*k, -14016-96*k))
                self.assertEqual(v.bits, (a, a | (b ^ (k % 2))))
                self.assertEqual(v.word, rr.pattern(a, b ^ (k % 2)))

    def test_independent_tail_and_scalar_steps(self):
        # Check the first return against the cell-by-cell implementation.
        row = rr.start(0, 1)
        row = Row(row.data, row.start, row.left, "10001011")
        for j in (rr.MODE, rr.DATA):
            v = list(rr.replay(row, 2, load=0))[-1]
            lo = j + v.origin
            self.assertEqual(list(row.cone(lo, lo, v.tick))[-1], ((v.word >> j) & 1,))
            self.assertEqual(v.word, rr.SECOND)

    def test_edit_data(self):
        for a, b in product(range(2), repeat=2):
            visits = rr.replay(rr.start(a, b), 10, edit=3)
            for k, v in enumerate(visits):
                d = b ^ (k % 2) ^ (k > 3)
                self.assertEqual(v.bits, (a, a | d))
                if k != 4:
                    self.assertEqual(v.word, rr.pattern(a, d))

    def test_edit_mode(self):
        for a, b in ((1, 1), (0, 1), (0, 0)):
            row = rr.start(0, 1)
            data = rr.DOCK + f"{rr.pattern(a,b):0{rr.SIZE}b}"[::-1]
            row = Row(data, row.start, row.left, "101")
            visits = list(rr.replay(row, 153, edit=2, address=rr.MODE, load=0))
            self.assertEqual(visits[2].bits, (a, a | b))
            for n, v in enumerate(visits[148:]):
                self.assertEqual(v.word, rr.pattern(1-a, 1-n % 2))
                self.assertEqual(v.bits, (1-a, (1-a) | (1-n % 2)))

    def test_bad_parameters(self):
        with self.assertRaises(ValueError):
            rr.start(1, 2)
        for args in ({"visits": 0}, {"visits": 1, "edit": 1},
                     {"visits": 1, "load": -1}, {"visits": 2, "address": 0}):
            with self.assertRaises(ValueError):
                list(rr.replay(rr.start(0, 0), **args))
