import unittest

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom_braid.bell110_ladder.forward_loom_braid_bell110_ladder import board, check_data, data, replay
from research.forward_loom_braid.bell110_link.forward_loom_braid_bell110_link import board as link
from research.general.orbits.orbits import EXE


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Ladder(unittest.TestCase):
    def test_same_installation(self):
        check_data()
        for a in (0, 1):
            self.assertEqual(board(2, data(a)), link(a))

    def test_cutoff(self):
        for a in (0, 1):
            with self.subTest(a=a):
                self.assertIsNone(replay(1, data(a)).first)
                self.assertEqual(replay(2, data(a)).first, 21479 if a else None)
                self.assertEqual(replay(3, data(a)).first, 21479 if a else 31558)

    def test_false_positive(self):
        for n, final in ((3, 255), (4, 48)):
            with self.subTest(n=n):
                r = replay(n, data(0))
                self.assertEqual(r.first, 31558)
                self.assertEqual(r.seen, ("01001", "01010", "11001"))
                self.assertEqual(r.gates, (176, 176, final))
                self.assertEqual(r.starts_checked, 31559)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            board(0, "")
        with self.assertRaises(ValueError):
            data(2)


if __name__ == "__main__":
    unittest.main()
