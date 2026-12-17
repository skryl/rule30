import unittest

from research.compass_queue.overview.compass_queue import launch
from research.forward_loom.depth.forward_loom_depth import raw
from research.forward_loom.ratio.forward_loom_ratio import plan
from research.general.sparse_tag.sparse_tag import PROGRAM, source


class RatioTest(unittest.TestCase):
    def test_all_outcomes(self):
        for u in range(1, 26):
            high, low = raw(3*u, u, 0), raw(2*u, 2*u, 0)
            p = plan(len(high))
            self.assertEqual(p, plan(len(low)))
            self.assertIsNone(source(low).mark)
            f = source(high)
            self.assertEqual(f.mark, p.index)
            self.assertEqual(len(f.rounds), p.passes+2)
            true_state = next(s for k, s in enumerate(PROGRAM.states(high, f.mark)) if k == f.mark)
            self.assertEqual(true_state, (3, p.tape))
            self.assertEqual(launch(0, high)+p.age, launch(3*p.index, p.tape))
            self.assertEqual(launch(0, low)-launch(0, high), p.gap)
            z = launch(0, low)+p.age
            self.assertEqual((z // (z & -z)) % 64, 1)
            t, r, e, a = p.layout()
            self.assertLess(t, r)
            self.assertLess(r, e)
            self.assertEqual(a-e, 612)

    def test_invalid(self):
        for n in [-28, 0, 28, 82, 112, 178]:
            with self.assertRaises(ValueError):
                plan(n)
