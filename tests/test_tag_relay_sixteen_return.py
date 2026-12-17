import unittest

from research.hidden_tile.holly_four.hidden_tile_holly_four import words
from research.tag_relay.sixteen.tag_relay_sixteen import DELAY
from research.tag_relay.sixteen_return.tag_relay_sixteen_land import ARRIVE
from research.tag_relay.sixteen_return.tag_relay_sixteen_message import MESSAGES, TICKS, clock, inspect
from research.tag_relay.sixteen_return.tag_relay_sixteen_return import PERIOD, board, replay


class SixteenReturn(unittest.TestCase):
    def test_six_cell_suffixes(self):
        widths = []
        for i, d in enumerate(DELAY):
            pairs, width, v, route = inspect(d)
            self.assertEqual(len(pairs), TICKS)
            self.assertEqual(pairs, clock())
            self.assertEqual(v, MESSAGES[i])
            self.assertLessEqual(route.bit_length(), 67*(TICKS-9*d))
            widths.append(width)
        self.assertEqual(min(widths), 45)
        self.assertEqual(len({m & 255 for m in MESSAGES}), 16)

    def test_same_sites(self):
        launch = board(0, backend="python")
        self.assertEqual((launch.start, len(launch.data)), (-7434, 8251))
        for i in range(16):
            x = board(i, backend="python")
            self.assertEqual(x.data[:PERIOD], launch.data[:PERIOD])
            self.assertEqual(x.data[PERIOD+30:], launch.data[PERIOD+30:])
            a = replay(i, backend="python")
            self.assertEqual(a[1:], (words()[1][i], DELAY[i], ARRIVE[i], words()[1][ARRIVE[i]]))
        self.assertEqual(len(set(ARRIVE)), 16)

    def test_target_and_spins(self):
        for k in (0, 3, 16):
            for i in range(16):
                a = replay(i, "0111001101", k, left="010011", right="10110")
                self.assertEqual(a[3], (ARRIVE[i]+k) % 16)
