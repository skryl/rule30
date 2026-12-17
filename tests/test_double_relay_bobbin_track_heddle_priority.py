"""Every setting, active and inactive positions, and all overlaps."""
import unittest
from itertools import product

from research.double_relay_bobbin_track.heddle.double_relay_bobbin_track_heddle import replay
from research.double_relay_bobbin_track.heddle_priority.double_relay_bobbin_track_heddle_priority import (
    SITES, TURNS, WAIT, RISE, HELD, board, check, heard,
)


class Priority(unittest.TestCase):
    def test_independent(self):
        base = board("0000", "1001", "01101")
        for v in map("".join, product("01", repeat=4)):
            x = board(v, "1001", "01101")
            self.assertEqual([j for j in range(-200, 3004) if x[j] != base[j]],
                             [j for j, b in zip(SITES, v) if b == "1"])

    def test_earliest_and_live_sites(self):
        for v in map("".join, product("01", repeat=4)):
            with self.subTest(v=v):
                visits, col = check(v)
                i = v.find("0")
                n = 4 if i < 0 else i+1
                self.assertEqual(visits, [(11*TURNS[j], int(v[j])) for j in range(n)])
                self.assertEqual([t for t, s in heard(col) if s == "rise"],
                                 [] if i < 0 else [11*TURNS[i]+2])
                self.assertEqual(check(v, "0011", "11101"), (visits, col))
                if i == 3 or i < 0:
                    self.assertEqual(col, replay(board(v), 3003).column)

    def test_all_overlaps(self):
        modes = {"wait": WAIT, "rise": RISE, "held": HELD}
        for a, b in product(modes, repeat=2):
            self.assertEqual(heard(modes[a]+modes[b]), [(2, a), (13, b)])

    def test_invalid(self):
        for v in ("0", "00000", "101A"):
            with self.assertRaises(ValueError):
                board(v)
        with self.assertRaises(ValueError):
            check("0101", ticks=66)


if __name__ == "__main__":
    unittest.main()
