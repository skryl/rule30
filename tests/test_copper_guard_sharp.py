import unittest

from research.copper_guard.sharp.copper_guard_sharp import hits, replay, twins
from research.coupler.wicket.coupler_wicket import mounted
from research.general.orbits.orbits import sample


class GuardSharpTests(unittest.TestCase):
    def test_known_low_times(self):
        for value, shifts, t in ((0, 0, 220), (7, 1, 44), (4375, 0, 2101)):
            row = mounted(f"{value:b}"[::-1], shifts)
            self.assertEqual(replay(row, 40, 26, t)[1:], (t, t+29, t+22))

    def test_shortest_range(self):
        row = mounted()
        for site in (17, 18):
            self.assertEqual(replay(row, site, 4, 220)[1:], (220, 227, 220))

    def test_exact_lower_bound(self):
        far, close = twins()
        for n in (20, 26, 63):
            windows = [(t, n-1, 2) for t in range(n+4)]
            _, y = sample(far, windows)
            _, x = sample(close, windows)
            self.assertEqual(x[:-1], y[:-1])
            self.assertNotEqual(x[-1][0], y[-1][0])
            self.assertEqual(hits(x, n), 1 << (n+3))
            self.assertEqual(hits(y, n), 0)

    def test_every_window(self):
        row = mounted("111", 1, "0110")
        n = 26
        self.assertEqual(replay(row, 40, n, 300)[1:], replay(row, 40, n, 300, "python")[1:])
        _, pairs = sample(row, [(t, 39, 2) for t in range(75)])
        for late in (False, True):
            mask = hits(pairs, n, late)
            size = n + (8 if late else 4)
            for t in range(len(pairs)+1-size):
                bit = hits(pairs[t:t+size], n, late) >> (size-1)
                self.assertEqual(bit, (mask >> (t+size-1)) & 1)
