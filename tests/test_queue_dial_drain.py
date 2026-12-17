from itertools import product
import unittest

from research.queue_dial.drain.queue_dial_drain import pad, replay, setup, value


class DialDrainTest(unittest.TestCase):
    def test_family_at_small_padding(self):
        for n in range(6):
            dates = set()
            for xs in map("".join, product("01", repeat=n)):
                d = replay(xs, "000", 2)
                self.assertEqual(d+14924*value(xs), replay("0"*n, "000", 2))
                dates.add(d)
                for y in range(1, 8):
                    self.assertIsNone(replay(xs, format(y, "03b"), 2))
            self.assertEqual(len(dates), 1 << n)

    def test_full_source(self):
        self.assertEqual(replay("", "0000", pad(0)).bit_length(), 215617)
        self.assertIsNone(replay("", "0110", pad(0)))

    def test_format(self):
        self.assertEqual(setup("10", "01", 0), "000100100000100000010")
        with self.assertRaises(ValueError):
            setup("2", "", 0)
