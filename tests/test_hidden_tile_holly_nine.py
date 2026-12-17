import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_nine.hidden_tile_holly_nine import DELAY, replay
from research.general.orbits.orbits import EXE


class NineTests(unittest.TestCase):
    def test_phase_and_distance(self):
        for i, n in ((-1, 64), (9, 64), (0, 63)):
            with self.assertRaises(ValueError):
                replay(i, n)

    def test_all_nine(self):
        rows = [replay(i, 64, backend="python", right="110011") for i in range(9)]
        self.assertEqual([k for _, k, _, _ in rows], list(DELAY))
        self.assertEqual(len(set(rows)), 9)
        for _, k, t, j in rows:
            self.assertEqual((t, j), (2038+9*k, -771+11*k))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_east(self):
        for i, k in enumerate(DELAY):
            _, _, t, j = replay(i, 5752, right="0110")
            self.assertEqual((t, j), (58918+9*k, 4917+11*k))


if __name__ == "__main__":
    unittest.main()
