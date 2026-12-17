import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import ALTERNATE, ARRIVE, PERIOD, board, replay, turn
from research.general.orbits.orbits import EXE


class NineReturnTests(unittest.TestCase):
    def test_domain(self):
        for bad in (-1, 9):
            with self.assertRaises(ValueError):
                board((), bad)
            with self.assertRaises(ValueError):
                turn(bad)

    def test_single_return(self):
        _, path = replay((8,), 8, backend="python", right="100")
        self.assertEqual(path, (8, 1))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_both_landings(self):
        for op, table, spins in ((0, ARRIVE, 5), (8, ALTERNATE, 4)):
            self.assertEqual(len(turn(op)), PERIOD)
            self.assertEqual(sorted(table), list(range(9)))
            for i, j in enumerate(table):
                _, path = replay((op,), i, right="01101101")
                self.assertEqual(path, (i, (j+spins)%9))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_trits(self):
        for i in range(9):
            a, b = divmod(i, 3)
            _, path = replay((4, 1, 2, 4, 0, 3, 1), i, right="10111")
            self.assertEqual(divmod(path[-1], 3), (b, (a+b)%3))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_destructive(self):
        for op in (6, 7):
            self.assertEqual(len({replay((op,), i)[1][-1] for i in range(9)}), 8)


if __name__ == "__main__":
    unittest.main()
