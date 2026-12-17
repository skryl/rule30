"""Finite-band checks and the explicit two-orbit period-17 example."""

import unittest

from research.forward_loom.seam.forward_loom_seam import packed, step


def injective(n, d, width):
    """Enumerate the whole cone of n+1 observations of width sites."""
    t = n*d
    known = {}
    for x in range(1 << (width+2*t)):
        data = x & ((1 << (width+t))-1)
        key = []
        for j in range(t+1):
            if j % d == 0:
                key.append((x >> t) & ((1 << width)-1))
            x = step(x)
        if known.setdefault(tuple(key), data) != data:
            return False
    return True


class TestSeamStrip(unittest.TestCase):
    def test_band(self):
        for n, d in ((1, 1), (4, 1), (1, 2), (2, 2), (1, 3)):
            self.assertTrue(injective(n, d, 2*d))

    def test_column(self):
        self.assertFalse(injective(1, 1, 1))

    def test_seventeen(self):
        # k=2, j=0, m=3, l=1. Lower site 1 after tick 65.
        bits = "011"+"0"*7+"11"
        origin = 65+97
        x = packed(bits, -origin, origin+70)
        for _ in range(65):
            x = step(x)
        self.assertEqual((x >> (origin+1)) & 1, 1)
        y = x ^ (1 << (origin+1))
        normal, changed = [], []
        for t in range(98):
            for result, row in ((normal, x), (changed, y)):
                z = row >> origin
                result.append(z)
                self.assertNotEqual(z & 3, 2)
                if t % 2 == 0:
                    self.assertEqual(z & 1, 1)
            x, y = step(x), step(y)
        self.assertEqual((normal[55] >> 2) & 1, 1)
        self.assertEqual((changed[55] >> 2) & 1, 0)

        def repeated(rows):
            return all(((rows[t+17] >> 17) ^ rows[t]) & (((1 << 40)-1) << 14) == 0
                       for t in range(0, 81, 20))

        self.assertFalse(repeated(normal) and repeated(changed))


if __name__ == "__main__":
    unittest.main()
