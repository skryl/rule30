"""Independent stationary lamp inputs and repeated one-site response."""
from itertools import product
import unittest

from research.general.lamp_stop import station_board as gates
from research.general.lamp_stop.station import board, install


class TestBoard(unittest.TestCase):
    def test_four(self):
        base = gates.encode(0, 0)
        for a, c in product((0, 1), repeat=2):
            with self.subTest(a=a, c=c):
                row = gates.encode(a, c)
                self.assertEqual([i for i in range(-150, 510) if base[i] != row[i]],
                                 [i for i in (29, 39) if row[i]])
                _, triple, end = gates.board(a, c)
                self.assertEqual(triple, f"{a}{1-a}{c}")
                self.assertEqual(end, 296 if a and c else None)
                reference = gates.board(a, c, suffix=(1 << 224)-1)
                self.assertEqual(reference[1:], (triple, end))

    def test_exclusion(self):
        self.assertEqual(gates.excluded(), (1342, 244, 0))
        # One previous miss is insufficient. At 1,2 both windows are closed.
        ordinary = gates.windows(install(0x4A5A8E), 4)
        self.assertNotIn(1, ordinary)
        self.assertNotIn(2, ordinary)
        self.assertIn(3, ordinary)

    def test_late(self):
        row = install(board().initial(66))
        choices = gates.windows(row, 1007, comparisons=(1005,))
        self.assertEqual(choices[-1], 1005)
        self.assertLessEqual(max(j-i for i, j in zip(choices, choices[1:])), 2)

    def test_wait(self):
        row = gates.encode(0, 1)
        choices = gates.windows(row, 1007)
        self.assertGreaterEqual(choices[-1], 1005)
        gates.windows(row, 1007, comparisons=(choices[-1],))

    def test_disabled(self):
        with self.assertRaises(ValueError):
            gates.windows(gates.encode(1, 1), 25, comparisons=(24,))
