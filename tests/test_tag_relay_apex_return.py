import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import WIDTHS
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.overview.tag_relay_apex_land import ARRIVE
from research.tag_relay_apex.overview.tag_relay_apex_message import DELAY, MESSAGES, clock, inspect
from research.tag_relay_apex.overview.tag_relay_apex_return import board, period, replay, tape


class ApexReturn(unittest.TestCase):
    def test_widths(self):
        self.assertEqual(len({word & 255 for word in MESSAGES}), 16)
        self.assertEqual(sorted(ARRIVE), list(range(16)))
        for i, delay in enumerate(DELAY):
            trace, width, value, _ = inspect(delay)
            self.assertEqual((trace, value), (clock(), MESSAGES[i]))
            self.assertGreaterEqual(width, 38)

    def test_bad_input(self):
        with self.assertRaises(ValueError):
            board(0, [-1])
        with self.assertRaises(ValueError):
            board(16, [0])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_all_unpadded_phases(self):
        ks = (0, 1)
        suffix = "10101100111"
        prefix = tape(ks, suffix)
        self.assertEqual(len(prefix), 33470+len(suffix))
        self.assertTrue(prefix.endswith(tape((0,))))
        for i, width in enumerate(WIDTHS):
            row = board(i, ks, suffix)
            self.assertEqual(row.data[:-width], prefix)
            _, ticks, labels = replay(i, ks, suffix, left="1001", right="10110")
            self.assertEqual(ticks, sum(map(period, ks)))
            self.assertEqual(labels, (i, ARRIVE[i], (ARRIVE[ARRIVE[i]]+1) % 16))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_four_decisions(self):
        _, ticks, path = replay(0, [0, 2, 5, 1], right="1")
        self.assertEqual(ticks, 4*16692+8*86)
        self.assertEqual(path, (0, 2, 12, 9, 13))
