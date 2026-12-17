from itertools import product
from unittest import TestCase

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import words
from research.transit.gauge.transit_gauge import board, inspect, replay, seed, stations


class Gauge(TestCase):
    def test_gap_encoding(self):
        for m, n in product(range(9), repeat=2):
            x = seed(m, n, "100101")
            self.assertEqual(x[-m-1], 1)
            self.assertEqual(x[n+1], 1)
            self.assertTrue(all(not x[j] for j in range(-m, n+1)))
            self.assertTrue(all(x[j] == j % 2 for j in range(-m-19, -m-1)))
            self.assertEqual("".join(str(x[j]) for j in range(n+2, n+8)), "100101")

    def test_all_small_thresholds(self):
        for m, n in product(range(9), repeat=2):
            x = seed(m, n, "100101")
            _, history = sample(x, ((t, -1, 4) for t in range(60)))
            result = inspect(history, n)
            self.assertEqual(result.high, min(m, n)+1 if m != n else None)
            self.assertEqual(result.order, n+1 if m >= n+2 else None)
            times = [t for t in range(len(history)-1) if history[t][1] == history[t+1][1] == "1"]
            self.assertEqual(times, [t for t, w in enumerate(history[:-1]) if w[:2] == "01"])

    def test_handoff(self):
        for a, b, v in product(range(4), range(4), range(2)):
            x = board(a, b, v)
            self.assertEqual(x[4*b+3], v)
            _, result, _ = replay(a, b, v, tail="10110")
            self.assertEqual(result.nand, 1-int(a > b)*v)

    def test_selector(self):
        for n in range(6):
            for suffix in words(3):
                x = seed(n+2, n, suffix)
                _, (cell,) = sample(x, [(n+2, 2, 1)], "python")
                expected = (x[n+2] & (x[n+3] | x[n+4])) ^ (n % 2)
                self.assertEqual(int(cell), expected)

    def test_causal_comparison(self):
        for a, b, v in product((1, 3, 5), (3,), (0, 1)):
            x = board(a, b, v)
            _, fixed, _ = replay(a, b, v)
            _, (changed,) = sample(x, [(4*b+3, 1, 1)], flip=(4*b+2, 2))
            self.assertEqual(fixed.nand ^ int(changed), int(a > b))

    def test_long_and_scalar(self):
        for a in (255, 256, 257):
            _, _, raw = replay(a, 256, 1)
            self.assertEqual(raw, replay(a, 256, 1, backend="python")[2])
        self.assertEqual(replay(4097, 4096, 0)[1].order, 16385)

    def test_relay(self):
        for a, b, v in product((2, 5, 11), (5,), (0, 1)):
            expected = "".join(str(1-int(a+2*d > b)*v) for d in range(b, -1, -1))
            self.assertEqual(stations(a, b, v)[1], expected)
            for d in range(1, b+1):
                _, bits = stations(a, b, v, change=d, tail="1110011")
                self.assertEqual(bits[-1] != expected[-1], a > b)
        self.assertEqual(stations(129, 128, 1, change=128)[1], "0" + "1"*128)

    def test_bad_input(self):
        for a, b, v in ((-1, 2, 0), (1, -1, 1), (2, 3, 2)):
            with self.assertRaises(ValueError):
                board(a, b, v)
        with self.assertRaises(ValueError):
            seed(1, 1, "2")
        with self.assertRaises(ValueError):
            replay(1, 2, 1, extra=-1)
