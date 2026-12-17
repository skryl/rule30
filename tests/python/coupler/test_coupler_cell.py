import unittest
from itertools import product

from research.coupler.cell.coupler_cell import BOARD, SHORT, board, replay
from research.general.orbits.orbits import sample


class CellTests(unittest.TestCase):
    def test_panel(self):
        for u, v, right in product((0, 1), (0, 1), (0, 3, 0xfff)):
            x = board(0x279aa+(u << 10)+(v << 15)+(right << 18))
            _, lines = sample(x, [(t, x.start, 12) for t in range(0, 45, 11)])
            self.assertEqual(lines[0][10], str(u))
            if not u:
                self.assertEqual(int(lines[1][::-1], 2), 0x88a)
                self.assertEqual(lines[2][10], str(v))
            self.assertTrue(all(line[3] == "1" for line in lines[:-1]))
            self.assertEqual(lines[-1][3] == "0", u and not v)

    def test_sharp(self):
        for k, seed in enumerate(SHORT, 1):
            self.assertEqual(replay(board(seed), 250)[1:],
                             (k, 22*k+44, 22*k+79))

    def test_long(self):
        for pin, k in ((0, 272), (1, 81)):
            x = board(BOARD ^ (pin << 200))
            self.assertEqual(x[x.start+200], pin)
            self.assertEqual(replay(x, 22*k+103)[1:], (k, 22*k+55, 22*k+90))
