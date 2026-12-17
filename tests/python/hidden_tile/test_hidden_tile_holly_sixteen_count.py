import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_sixteen_count.hidden_tile_holly_sixteen_count import BEAT, DEADLINE, PERIOD, matches, replay
from research.general.orbits.orbits import EXE


class SixteenCountTests(unittest.TestCase):
    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(-1)
        with self.assertRaises(ValueError):
            replay(5, 0)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_states(self):
        for i, k in enumerate(DEADLINE):
            with self.subTest(i=i):
                _, path, highs, _ = replay(i, right="111000101")
                self.assertEqual(highs, "11111" if k is None else "1"*k + "0"*(5-k))
                if k is not None:
                    self.assertEqual(path[k], 0)
                    self.assertNotIn(0, path[:k])
                else:
                    self.assertNotIn(0, path)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_every_tick(self):
        _, p, _, quiet = replay(7, 6, full=True)
        self.assertEqual(p, (7, 8, 8, 8, 8, 8, 8))
        _, p, _, stopped = replay(5, 6, right="1011", full=True)
        self.assertEqual(p, (5, 6, 4, 1, 0, 0, 0))
        self.assertEqual(len(quiet), 6*PERIOD)
        self.assertEqual(matches(quiet), ())
        self.assertEqual(matches(stopped), (4*PERIOD+653, 5*PERIOD+653))
        difference = [k for k, (a, b) in enumerate(zip(quiet, stopped, strict=True)) if a != b]
        self.assertEqual(difference, [4*PERIOD+BEAT, 5*PERIOD+BEAT])


if __name__ == "__main__":
    unittest.main()
