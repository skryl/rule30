from itertools import product
import unittest

from research.queue_dial.choir.queue_dial_choir import calendar, lane, pack, replay, verify_dates


class Choir(unittest.TestCase):
    def test_phase(self):
        for address in range(-250, 250):
            t = lane(address)
            self.assertIn(t, range(143))
            self.assertEqual((38+address+40*t) % 143, 34)
        self.assertEqual(len(pack("1011")), 143*(4+142))

    def test_full_timing(self):
        for n in range(3):
            speed, delay, due = calendar(n)
            self.assertEqual(delay % speed, 0)
            self.assertGreater(due, 500*delay)
            words = ["".join(v) for v in product("01", repeat=n)]
            for a, b in product(words, repeat=2):
                self.assertEqual(verify_dates(a, b), 1340*n+464 if a == b else None)

    def test_short(self):
        self.assertEqual(replay("", "")[1:], (98, 285, (1865, None)))
        self.assertEqual(replay("0", "1")[1:], (69, 1151, (None, None)))
        self.assertEqual(replay("1", "1")[1:], (69, 1151, (4758, None)))
