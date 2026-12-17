import unittest

from research.moving_reel.duo.moving_reel_duo import records, replay, slot, trace
from research.general.orbits.orbits import EXE


class DuoTests(unittest.TestCase):
    def test_source(self):
        for m in range(4):
            for j in range(4-m):
                for b in (0, 1):
                    u, v, blank = trace(m, j, b)
                    self.assertEqual(len(u), j+1)
                    self.assertEqual(u[-1].write, 1)
                    self.assertEqual(bool(v), j % 2 != b)
                    if v:
                        self.assertEqual(len(v), m+1)
                        self.assertEqual([c.residue for c in v],
                                         [1+n % 2 for n in range(m+1)])
                        self.assertEqual(v[-1].write, 1)
                    self.assertEqual(blank is not None, j % 2 == b or m % 2 == 0)

    def test_indices(self):
        for j in range(200):
            for k in range(17):
                p = slot(j, k)
                self.assertGreaterEqual(p, j+1)
                self.assertEqual(p % 12, 8 if k % 2 else 2)

    def test_contacts(self):
        for b, t, other in [(0, 9222, 18473), (1, 18473, 9222)]:
            run = replay(0, 0, b, "python")
            self.assertEqual((run.first, run.forced_first), (t, other))
            self.assertIsNone(run.forced_next)

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_double(self):
        left, right = (replay(0, 1, b) for b in [0, 1])
        self.assertEqual((left.first, right.first), (18473, 18418))
        self.assertEqual(left.forced_first, right.first)
        self.assertEqual(right.forced_first, left.first)

    def test_negative(self):
        with self.assertRaises(ValueError):
            records(-1, 0, 1)
