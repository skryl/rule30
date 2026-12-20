"""Prefix visits to the live register steer the column on an ordinary orbit."""

import unittest

from research.general.orbits.orbits import EXE
from research.hidden_tile.follow.hidden_tile_follow_path import plate
from research.hidden_tile.follow.hidden_tile_follow_wander_count import Record, install, replay


class Count(unittest.TestCase):
    def test_layout(self):
        west = "".join(plate(1, (22+13*i) % 34)[::-1] for i in range(34))
        for n, m in [(0, 0), (1, 1), (2, 0), (1, 2)]:
            data = Record("1"*m, "0"*(m+1))
            x = install("0"*n, "1"*n, [data]*n)
            i = -x.start % 40596
            self.assertEqual(x.left, west[i:]+west[:i])
            self.assertEqual((x.start+len(x.data)-764) % 390, 0)
        with self.assertRaises(ValueError):
            Record("0", "111")
        with self.assertRaises(ValueError):
            install("11", "00", [Record("", "0")])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_earlier_records(self):
        b = [Record("", "1"), Record("", "0")]
        h = replay("11", "01", b)
        self.assertEqual((h.time, h.row, h.column, h.later), (108388, 1, 0, 0))
        self.assertIsNone(replay("10", "01", b).time)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_change_one_live_bit(self):
        b = [Record("1", "01")]
        h = replay("1", "1", b)
        self.assertEqual((h.time, h.bit, h.column, h.later), (509479, 1, 1, 1))
        h = replay("1", "1", b, flip=0)
        self.assertEqual((h.time, h.bit, h.column, h.later), (499513, 0, 0, 0))


if __name__ == "__main__":
    unittest.main()
