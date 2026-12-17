from itertools import product
from unittest import TestCase

from research.compass_bell.overview.compass_bell import Target, charge, preview
from research.compass_bell.bridge.compass_bell_bridge import FOUR, SEED, check, period, receive, time
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, words


class TestBellBridge(TestCase):
    def test_every_tick(self):
        windows = [(t, t-12, 13) for t in range(833)]
        _, a = sample(SEED, windows)
        _, b = sample(SEED, windows, "python")
        self.assertEqual(a, b)
        self.assertEqual([i for i, w in enumerate(a) if w == "0"*12+"1"], [0, 416, 832])

    def test_top_extension(self):
        for d in (12, 13):
            x = Row("1010111"+"0"*d+SEED.data, -d-7, "101", SEED.right)
            t = period(d)
            windows = [(t+u, t-d//2-1, 2) for u in range(d//2)]
            windows.append((t+d//2, t-d//2-d % 2, 1+d % 2))
            self.assertEqual(sample(x, windows)[1], ["00"]*(d//2)+["01" if d % 2 else "1"])

    def test_period(self):
        expected = (0, 1, 1, 2, 2, 3, 3, 3, 4, 5, 5, 5, 6)
        for d, k in enumerate(expected, 12):
            self.assertEqual(period(d), 416 << k)
        with self.assertRaises(ValueError):
            period(11)

    def test_launch_arithmetic(self):
        z = 2**61+3
        for m, j, bit, w in product(range(4), range(10), "01", words(3)):
            p = Target(FOUR.program, m)
            a = time(p, z, j, bit+w)
            b = time(p, z, j+1, w)
            self.assertEqual(b-a, (charge(p, j, bit)+preview(p, j+1, w)) << (5+6*j))
            self.assertEqual(b, (a//(2048 << (6*j))+1)*(2048 << (6*j)))
            self.assertEqual(a & -a, 32 << (6*j))
            self.assertEqual(a % 13 == 0, p.armed(j) and bit == "1")

    def test_stationary_pair(self):
        for m, j, w in product(range(2), (0, 1, 4, 101), ("", "0", "1", "011", "1110")):
            p = Target(FOUR.program, m)
            for d in (12, 13):
                r = check(p, 373, j, w, d)
                self.assertEqual(r.heard, p.armed(j) and w[:1] == "1" and (d == 12 or j > 0))

    def test_generated(self):
        self.assertEqual(list(FOUR.program.states("1", 1)), [(0, "1"), (1, "1")])
        a = check(FOUR, 0, 0, "1", full=True)
        b = check(FOUR, 0, 1, "1", 20)
        self.assertEqual((a.age, b.age, b.age-a.age), (5344, 3008512, 3003168))
        self.assertFalse(a.heard)
        self.assertTrue(b.pulse)
        self.assertEqual(b.pair, ("00",)*10+("1",))

    def test_off_schedule(self):
        t = time(FOUR, 0, 0, "")
        self.assertEqual(t, 736)
        self.assertFalse(receive(t).heard)
        self.assertTrue(receive(t+96, full=True).heard)
