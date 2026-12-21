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

    def test_live_branch(self):
        for j, h, d, e in product(range(4), range(2), range(2), range(2)):
            b = triple.raw(j, h, d, e)
            f = triple.raw(j, h, d, e, edit="trigger")
            expected = e ^ ((d & (1-h)) ^ (j%2) if j//2%2 else 1-h)
            self.assertEqual(b.branch, expected)
            self.assertEqual(b.selector, 1-b.trigger)
            self.assertEqual((b.selector, b.branch), (1-f.selector, 1-f.branch))

    def test_distance(self):
        for j in (50, 51, 512, 4097):
            t = triple.raw(j, 1, 0, 1)
            self.assertEqual(t.clock, tuple("0"+str(i%2) for i in range(j//2+1)))
            self.assertTrue(t.failed())
            self.assertEqual(t.output, triple.operation(j, 1, 0, 1))
            f = triple.raw(j, 1, 0, 1, edit="trigger")
            self.assertNotEqual(f.branch, t.branch)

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
                f = triple.replay(weights, i, digit=digit, edit="trigger")
                self.assertEqual((f.selector, f.branch), (1-t.selector, 1-t.branch))

    def test_original(self):
        weights = (1, 2, 4, 8)
        for i in range(16):
            k = (i & -i).bit_length()-1 if i else 0
            for digit in range(k+1):
                t = triple.replay(weights, i, digit=digit, original=True)
                f = triple.replay(weights, i, digit=digit, original=True, edit="trigger")
                j = t.offset
                h, d, e = map(int, t.memory)
                self.assertEqual(h, (i >> digit) & 1)
                self.assertEqual(t.trigger, h if j%2 else h ^ (j//2%2))
                expected = e if not j else (1 ^ e ^ (d & (1-h))) if j//2%2 else (e ^ h ^ j%2)
                self.assertEqual(t.branch, expected)
                self.assertEqual((f.selector, f.branch), (1-t.selector, 1-t.branch))
                if h:
                    self.assertTrue(t.failed())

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
