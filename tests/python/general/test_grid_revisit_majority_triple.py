from itertools import product
import os
import unittest

from research.general.grid_revisit import grid_revisit_majority_triple as triple
from research.general.grid_revisit.grid_revisit_majority_shift import EXE, index, memory


class TripleTests(unittest.TestCase):
    def test_truth_table(self):
        for j, h, d, e in product(range(4), range(2), range(2), range(2)):
            t = triple.raw(j, h, d, e)
            self.assertEqual(t.failed(), bool(h or (d and not j%2)))
            self.assertEqual(t.memory, f"{h}{d}{e}")
            self.assertEqual(t.output, triple.operation(j, h, d, e))

    def test_distance(self):
        for j in (50, 51, 512, 4097):
            t = triple.raw(j, 1, 0, 1)
            self.assertEqual(t.clock, tuple("0"+str(i%2) for i in range(j//2+1)))
            self.assertTrue(t.failed())
            self.assertEqual(t.output, triple.operation(j, 1, 0, 1))

    def test_causal(self):
        for j, d, e in product(range(8), range(2), range(2)):
            b = triple.raw(j, 1, d, e)
            r = triple.raw(j, 1, d, e, edit="repair")
            f = triple.raw(j, 1, d, e, edit="west")
            c = j//2%2
            self.assertEqual(r.output != b.output, d == c if j%2 else bool(d or c))
            self.assertEqual(f.output != b.output, d == c if j%2 else not c)

    def test_generated(self):
        weights = (1, 2, 4, 8)
        for i in range(16):
            k = (i & -i).bit_length()-1 if i else 0
            for digit in range(k+1):
                t = triple.replay(weights, i, digit=digit)
                j = index(digit)
                h, d, e = bits = tuple(int(b) for b in t.memory)
                self.assertEqual(t.offset, j)
                self.assertEqual(h, (i >> digit) & 1)
                self.assertEqual(int(t.memory[::-1], 2), memory(i, j+3) >> j)
                self.assertEqual(t.failed(), bool(h or (d and not j%2)))
                self.assertEqual(t.output, triple.operation(j, *bits))

    @unittest.skipUnless(os.environ.get("RULE30_SHIFT_DOCK") and EXE.is_file(),
                         "set RULE30_SHIFT_DOCK=1 for the full combined replay")
    def test_dock(self):
        for i in (0, 1):
            t = triple.replay((1,), i, alarm=True)
            self.assertEqual((t.alarm, t.failed()), (bool(i), bool(i)))
            self.assertEqual(t.output, i)

    def test_domain(self):
        for kwargs in (dict(digit=2), dict(digit=-1), dict(radius=1), dict(edit="bad")):
            with self.assertRaises(ValueError):
                triple.replay((1,), 1, **kwargs)
