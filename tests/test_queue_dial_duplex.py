from itertools import product
import unittest

from research.queue_dial.duplex.queue_dial_duplex import calendar, replay, source


class Duplex(unittest.TestCase):
    def test_independence(self):
        for m in range(5):
            words = [source(m, a, b) for a, b in product("01", repeat=2)]
            dates = [calendar(w)[1] for w in words]
            self.assertEqual(dates[0]+dates[3], dates[1]+dates[2])
            self.assertEqual(len(set(dates)), 4)

    def test_controls(self):
        self.assertEqual(replay(0, "0", "0")[2:], (9016004005068802, None, 43))
        self.assertEqual(replay(0, "1", "1")[2:], (2207680561153, None, 43))

    def test_scale(self):
        for a, b, pad in product("01", repeat=3):
            _, j, periods, event, other = replay(2, a, b, pad)
            self.assertEqual(j, 3286)
            self.assertEqual(periods == 0, a != b)
            self.assertEqual((event, other), (43, None) if a != b else (None, 43))
