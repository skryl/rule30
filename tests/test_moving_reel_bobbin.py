import unittest

from research.moving_reel.bobbin.moving_reel_bobbin import replay, right, source, status
from research.general.orbits.orbits import EXE


class BobbinTests(unittest.TestCase):
    def test_source(self):
        self.assertEqual(right(1), "333033"*5)
        for i in range(4):
            for j in range(4):
                rows, t = status(i, j)
                self.assertEqual(t is not None, j <= i)
                if t is not None:
                    self.assertEqual(len(rows), i+5)
                else:
                    self.assertEqual(rows[-1][1].write, 4)
                    self.assertTrue(rows[-1][1].ones)
                    self.assertNotIn(3, rows[-1][1].ones)
        self.assertTrue(source(0, 0).endswith("01000"*4+"0"))

    def test_contacts(self):
        for i, j, empty, tick in [(0, 0, 684, 26), (2, 2, 20169, 598),
                                  (2, 0, 9344, 26), (3, 1, 47264, 312)]:
            trial = replay(i, j, "python")
            self.assertEqual((trial.emptied, trial.first), (empty, tick))
            self.assertEqual(trial.snapshots, j+1)

    def test_exchange(self):
        for i, j in [(0, 1), (0, 3), (1, 3), (2, 3)]:
            trial = replay(i, j, "python")
            self.assertIsNone(trial.first)
            self.assertIsNone(trial.emptied)
            self.assertEqual(trial.released, 286*j+26)
            self.assertEqual(trial.snapshots, i+1)

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        for i, j in [(2, 3), (2, 2)]:
            a, b = replay(i, j), replay(i, j, "python")
            self.assertEqual((a.first, a.released), (b.first, b.released))

    def test_negative(self):
        with self.assertRaises(ValueError):
            right(-1)
