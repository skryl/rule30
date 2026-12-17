"""Full register cycles without changing any evolving cell."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_home.hidden_tile_holly_home import ARRIVE, LABEL, PERIOD, board, packet, replay
from research.general.orbits.orbits import EXE


class Mapping(unittest.TestCase):
    def test_preserve_all_values(self):
        self.assertEqual(sorted(LABEL), list(range(8)))
        self.assertEqual(sorted(ARRIVE), list(range(8)))
        for i in range(8):
            self.assertEqual(replay((), i), (i,))
        with self.assertRaises(ValueError):
            replay((), -1)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Orbit(unittest.TestCase):
    def test_common_program(self):
        fs = (tuple(range(8)),)
        bits = set()
        for i in range(8):
            row = board(fs, i)
            self.assertEqual(row.start, -PERIOD)
            bits.add(row.data[:-len(packet(i))])
            self.assertEqual(replay(fs, i, right="110001"), (i, i))
        self.assertEqual(len(bits), 1)

    def test_feedback(self):
        fs = ((2, 3, 4, 5, 6, 7, 0, 1), (7, 6, 5, 4, 3, 2, 1, 0), (0, 0, 0, 0, 2, 2, 3, 7))
        for i in (4, 7):
            v = fs[0][i]
            w = fs[1][v]
            self.assertEqual(replay(fs, i), (i, v, w, fs[2][w]))


if __name__ == "__main__":
    unittest.main()
