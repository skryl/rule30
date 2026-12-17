"""Read ordinary consecutive cells from a single fixed column."""

import unittest

from research.coupler.wicket.coupler_wicket import mounted
from research.general.orbits.orbits import sample


def trace(x, ticks):
    _, rows = sample(x, [(t, x.start+3, 1) for t in range(ticks+1)])
    return "".join(rows)


class SignalTests(unittest.TestCase):
    def test_pair(self):
        hot, cold = [trace(mounted(f"{n >> 4:b}"[::-1]), 22) for n in (0x25a, 0x24a)]
        self.assertEqual(hot[:9], cold[:9])
        self.assertEqual(hot[:12], "111110100100")
        self.assertEqual(cold[:12], "111110100001")
        self.assertEqual(cold[22], "0")
        for w in ("101001", "10010"):
            self.assertEqual(hot.index(w)+len(w), 16-len(w))
            self.assertEqual(cold.index(w)+len(w), 27-len(w))

    def test_late(self):
        for seed, k in ((2377, 101), (4885, 176), (4375, 191)):
            x = mounted(f"{seed:b}"[::-1])
            s = trace(x, 11*k+5)
            self.assertEqual(s[::11], "1"*k+"0")
            self.assertEqual(s.index("101001")+5, 11*k-2)
            self.assertEqual(s.index("10010")+4, 11*k-1)
            _, rows = sample(x, [(11*k-1, x.start, 5), (11*k, x.start, 4)],
                             flip=(11*k-1, x.start+3))
            self.assertEqual(rows[1], "0101")

    def test_all_rounds(self):
        shapes = set()
        for z in range(1 << 11):
            x = 10+16*z
            s = ""
            for i, left in enumerate("10111101111"):
                s += str(x >> 3 & 1)
                x = (x*2+int(left)) ^ (x | (x >> 1))
            s += str(x >> 3 & 1)
            shapes.add(s)
            self.assertEqual("101001" in s, s[-1] == "0")
            self.assertEqual("10010" in s, s[-1] == "0")
        self.assertEqual(len(shapes), 5)
