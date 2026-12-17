"""Fixed-background finite command streams and exact final acceptance."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_serial.hidden_tile_holly_serial import COUNT, FINAL, WORD, WEST, Machine, board, left, replay
from research.general.orbits.orbits import EXE


class Compilation(unittest.TestCase):
    def test_source(self):
        for k in range(24):
            i = COUNT.init
            states = {i}
            for f in COUNT.commands("10"*k):
                i = f[i]
                states.add(i)
            self.assertEqual(i == 4, k % 8 == 1)
            if k >= 7:
                self.assertEqual(states, set(range(8)))
        with self.assertRaises(ValueError):
            COUNT.commands("02")
        with self.assertRaises(ValueError):
            Machine(0, ((0,), (1,)), frozenset())

    def test_width(self):
        self.assertEqual((len(FINAL), len(WORD), len(WEST)), (69842, 69475, 101))
        for n in range(500):
            self.assertLessEqual(11-left(n), 10817+709278*n)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Orbit(unittest.TestCase):
    def test_fixed_exteriors(self):
        for i in (4, 7):
            row = board((), i)
            self.assertEqual((row.start, row.left, row.right), (left(0), WEST, "0"))
            self.assertEqual(row.start+len(row.data), 11)
            self.assertEqual(4*row[4]+2*row[6]+row[7], i)

    def test_accept(self):
        q = replay("1")
        self.assertEqual(q.states, (4, 5, 4))
        self.assertEqual(q.marks, (965, 140039))
        self.assertEqual(q.alarms, (140039,))

    def test_reject_two_earlier_marks(self):
        q = replay("0")
        self.assertEqual(q.states, (4, 4, 0))
        self.assertEqual(q.marks, (965, 70502))
        self.assertEqual(q.alarms, ())


if __name__ == "__main__":
    unittest.main()
