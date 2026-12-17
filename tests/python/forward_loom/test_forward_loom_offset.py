import unittest
from itertools import product

from research.compass_queue.overview.compass_queue import launch
from research.forward_loom.balance.forward_loom_balance import score
from research.forward_loom.offset.forward_loom_offset import raw, schedule, script
from research.general.sparse_tag.sparse_tag import PROGRAM, source


class OffsetTest(unittest.TestCase):
    def test_strobe(self):
        for d, m, n, b in product(range(3), range(4), range(4), range(2)):
            w = raw(d, m, n, b)
            p, l, i, age = schedule(len(w))
            self.assertEqual((p, l), (d, m+n))
            self.assertEqual(len(w), 28*(1 << d)*(2*(m+n)+3))
            path = source(w)
            self.assertEqual(path.mark is not None, m+b != n+1)
            if path.mark is not None:
                self.assertGreaterEqual(path.mark, i+14)
            initial = launch(0, w)
            key = initial+age
            for j, _, tape in path.rounds[:d+1]:
                self.assertLess(launch(3*j, tape), key)
            mid = [launch(3*j, tape) for j, (_, tape)
                   in enumerate(PROGRAM.states(w, i+14)) if j >= i-14]
            self.assertLess(mid[0], key)
            self.assertLess(key, mid[-1])
            self.assertEqual(key in mid, m in (n, n+1) and bool(b))
            if m in (n, n+1):
                if b:
                    self.assertEqual(key, mid[14])
                else:
                    self.assertLess(mid[8], key)
                    self.assertLess(key, mid[9])

    def test_margin(self):
        for d, m, n in product(range(3), range(7), range(7)):
            work, threshold = script(raw(d, m, n, 0))
            self.assertEqual(script(raw(d, m, n, 1)), (work, threshold))
            width = 4*(m+n)+2
            self.assertEqual((threshold, len(work), work.count("-")), (2*width, 5*width+4, width))
            for s in range(2):
                margin = score(work, s)-threshold
                self.assertEqual(margin, 4*(2*s-1)*(m+s-n-1))
                if m == n:
                    self.assertEqual(margin, 4*(1-s))
                if m == n+1:
                    self.assertEqual(margin, 4*s)

    def test_invalid(self):
        for value in [0, 1, 28, 112]:
            with self.assertRaises(ValueError):
                schedule(value)
