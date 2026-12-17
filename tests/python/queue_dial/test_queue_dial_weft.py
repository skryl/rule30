from itertools import product
import unittest

from research.queue_dial.weft.queue_dial_weft import calendar, replay, verify_dates


class Weft(unittest.TestCase):
    def test_dates(self):
        for n in range(4):
            words = ["".join(v) for v in product("01", repeat=n)]
            for a, b in product(words, repeat=2):
                self.assertEqual(verify_dates(a, b), 1340*n+464 if a == b else None)

    def test_calendar(self):
        for n in [0, 1, 10, 111]:
            c = calendar(n)
            self.assertEqual(c.delay % (143*c.unit), 0)
            self.assertEqual(c.launch+2*(c.pin-19)-1, c.due)

    def test_short(self):
        self.assertEqual(replay("", "", [0, 44, 77])[1:], (721, 6, 4))
        self.assertEqual(replay("10", "10", [0, 44, 77])[1:], (5363, 6, 4))
        self.assertEqual(replay("10", "01", [0, 44, 77])[1:], (None, 6, 6))
