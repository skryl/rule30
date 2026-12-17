import unittest

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom.selvedge.forward_loom_selvedge import (ANCHOR, PERIOD, SENSOR, padding, panel, replay, trace)
from research.hidden_tile.holly_home.hidden_tile_holly_home import stock
from research.general.orbits.orbits import EXE


class SelvedgeTests(unittest.TestCase):
    def test_all_lengths(self):
        for n in range(1000):
            p, c = padding(n)
            self.assertIn(c, range(5))
            self.assertIn(p, range(21))
            self.assertEqual((54*(n+p)+23*c) % 101, 68)
            self.assertEqual(padding(n+101), (p, c))

    def test_counts(self):
        for k in range(8):
            ops = (0,)*k+(5,)+(0,)*(7-k)
            marks = [trace(ops, i)[1] for i in range(9)]
            self.assertEqual(marks.count(()), 8)
            self.assertIn((ANCHOR+PERIOD*k,), marks)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs native replay")
    def test_sensor(self):
        ops = (5, 4, 6, 4, 1)
        x = replay(ops, 4)
        y = replay(ops, 0)
        self.assertEqual(x.alarms, (ANCHOR,))
        self.assertFalse(y.alarms)
        self.assertEqual([j for j, (a, b) in enumerate(zip(x.column, y.column)) if a != b],
                         [ANCHOR+486])
        self.assertEqual(x.column[ANCHOR+486], "0")
        material = panel(ops)
        self.assertEqual(material.turns, 5)
        self.assertEqual(material.overlap, 2*material.release)
        z = material.board(4)
        for j in range(303):
            self.assertEqual(int(z.left[j % 101]), stock(111+z.start-1-j))
        for t in range(x.release, len(x.column)):
            self.assertEqual(int(x.column[t]), stock(111+SENSOR+10*t))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            padding(-1)
        with self.assertRaises(ValueError):
            panel((9,))
        with self.assertRaises(ValueError):
            replay((), 9)


if __name__ == "__main__":
    unittest.main()
