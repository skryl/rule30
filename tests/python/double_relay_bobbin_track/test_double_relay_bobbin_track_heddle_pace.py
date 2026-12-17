"""Variable intervals, edits, and the unrestricted event bound."""
import unittest
from itertools import product

from research.double_relay_bobbin_track.heddle_pace.double_relay_bobbin_track_heddle_pace import (
    FAR, SITES, WORD, board, certify, check, dates, signals,
)
from research.flare.first.flare_first import packed


class Pace(unittest.TestCase):
    def test_free_inputs_and_tail(self):
        for tail in ("0", "1", "11001"):
            base = board("000", "1001", tail)
            for z in product("01", repeat=3):
                v = "".join(z)
                row = board(v, "1001", tail)
                self.assertEqual([j for j in range(-200, 350) if row[j] != base[j]],
                                 [j for j, b in zip(SITES, v) if b == "1"])
                self.assertEqual("".join(str(row[j]) for j in range(106, 110)), "1001")
                d = check(v, "1001", tail)
                self.assertEqual(tuple(d[:4]), dates(v))
                self.assertEqual([u-t for t, u in zip(d[:3], d[1:4])],
                                 [22 if b == "1" else 33 for b in v])

    def test_scalar_cones(self):
        for z in product("01", repeat=3):
            v = "".join(z)
            row = board(v)
            cols = list(row.cone(3, 5, 110))
            d = signals("".join(str(c[0]) for c in cols))
            self.assertEqual(tuple(d[:4]), dates(v))
            for j, b in zip(d, z):
                self.assertEqual(cols[j+20][2], int(b))
                self.assertEqual(cols[j+21][1], int(b))
                self.assertEqual(cols[j+22][0], 1-int(b))

    def test_unrestricted_upper_bound(self):
        self.assertEqual(certify(), (1106, 458, 305, 107, 0))
        extension = packed(FAR >> 106, 579-106)
        for tail in ("0", "1011"):
            self.assertEqual([t for t in check("000", extension, tail) if 520 <= t <= 575],
                             [520, 575])

    def test_windows_and_invalid(self):
        self.assertEqual(signals("111" + WORD + WORD), [3, 12])
        with self.assertRaises(ValueError):
            board("00")
        with self.assertRaises(ValueError):
            dates("1001")
        with self.assertRaises(ValueError):
            check("000", ticks=105)


if __name__ == "__main__":
    unittest.main()
