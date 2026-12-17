"""Holly with the same fixed backgrounds at every depth."""

import os
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_fixed.hidden_tile_holly_fixed import WEST, board, boundary, horizon, replay
from research.general.orbits.orbits import EXE


class Bounds(unittest.TestCase):
    def test_size(self):
        for k in range(100):
            n = horizon("10"*k, k)
            self.assertEqual(n, 6+7*k)
            self.assertLessEqual(84-boundary(n), 12482+709278*n)
        with self.assertRaises(ValueError):
            horizon("", -1)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file() and os.getenv("HOLLY_FIXED_FULL"),
                     "slow fixed-patch and sensor replay")
class Orbit(unittest.TestCase):
    def test_fixed(self):
        n = horizon("1", 0)
        z = board("00", "1")
        w = board("11", "1")
        self.assertEqual((z.start, z.left, z.right), (boundary(n), WEST, "0"))
        self.assertEqual([z.start+k for k, (a, b) in enumerate(zip(z.data, w.data)) if a != b],
                         [73, 78])
        self.assertEqual(replay("11", "1", full=True).alarms, ())
        hit = replay("11", "1", flip=0, full=True)
        self.assertEqual(hit.marks, (626954,))
        self.assertEqual(hit.alarms, hit.marks)

    def test_earlier(self):
        hit = replay("01", "")
        self.assertEqual(hit.marks, (209732, 279269, 348806, 418343))
        self.assertEqual(hit.alarms, (418343,))


if __name__ == "__main__":
    unittest.main()
