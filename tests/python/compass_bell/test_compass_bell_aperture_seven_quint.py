from itertools import product
import unittest

from research.compass_bell.seven_quint.compass_bell_aperture_seven_quint import encode, replay, source


class FiveReadStates(unittest.TestCase):
    def test_literals(self):
        n = 24
        row = encode(n, 0, 0, 0, 16)
        clock, data = source(n, 0, 0, 0, 16)
        for a, b, z in product(range(2), repeat=3):
            other = encode(n, a, b, z, 16)
            size, new = source(n, a, b, z, 16)
            self.assertEqual(size, clock)
            changed = {i for i, flag in ((365, a), (375, b), (192, z)) if flag}
            self.assertEqual({row.start+j for j, (x, y) in
                              enumerate(zip(row.data, other.data)) if x != y}, changed)
            self.assertEqual({j+row.start-1 for j, (x, y) in
                              enumerate(zip(data, new)) if x != y}, changed)

    def test_eight_arrivals(self):
        for n in (24, 35):
            times = {replay(n, a, b, z).first for a, b, z in product(range(2), repeat=3)}
            self.assertEqual(len(times), 8)
            for a, b in product(range(2), repeat=2):
                later = replay(n, a, b, 0, edit=True)
                self.assertGreater(later.first, replay(n, a, b, 0).first)

    def test_all_maps(self):
        for g in range(32):
            for a, b in product(range(2), repeat=2):
                x = replay(24, a, b, 0, g)
                y = replay(24, a, b, 1, g)
                z = replay(24, a, b, 0, g, edit=True)
                self.assertEqual(x.first, 1742 if (g >> (a+2*b)) & 1 else None)
                self.assertEqual(y.first, 1742 if g & 16 else None)
                self.assertEqual(z.first, y.first)


if __name__ == "__main__":
    unittest.main()
