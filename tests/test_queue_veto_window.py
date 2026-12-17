import unittest
from itertools import product

from research.queue_veto.window.queue_veto_window import HEADER, RATE, replay, reduced, source


class WindowTests(unittest.TestCase):
    def test_launch_dates(self):
        self.assertEqual((len(HEADER), RATE), (72, 1 << 42))
        for n in range(4):
            dates = set()
            for bits in product("01", repeat=n):
                word = "".join(bits)
                self.assertEqual(len(source(word)), 4*(26*n+5))
                dates.add(replay(word))
            self.assertEqual(len(dates), 1 << n)

    def test_short_physical_route(self):
        for word in ("", "0", "1", "110", "0111"):
            _, hit = reduced(word)
            self.assertEqual(hit is None, bool(word.count("1") % 2))
