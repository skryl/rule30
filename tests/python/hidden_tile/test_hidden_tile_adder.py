import unittest
from itertools import product

from research.hidden_tile.adder.hidden_tile_adder import cascade, install, replay


class AdderTests(unittest.TestCase):
    def test_input_sites(self):
        m = 7
        x = install(m, 0, 0)
        for a, b in product(range(2), repeat=2):
            y = install(m, a, b)
            self.assertEqual((y.left, y.right, y.start), (x.left, x.right, x.start))
            self.assertEqual(len(y.data), 78 * m + 52)
            sites = [x.start + i for i, z in enumerate(y.data) if z != x.data[i]]
            self.assertEqual(sites, b * [-68 * m - 10, -68 * m - 9] +
                             a * [10 * m - 10, 10 * m - 9])
            self.assertEqual(y[10 * m + 3], 1)

    def test_scalar_and_diagnostic(self):
        for m in (2, 5):
            for a, b in product(range(2), repeat=2):
                _, (_, _, result), edited = replay(m, a, b, scalar=True)
                self.assertEqual(int(result, 2), a + b)
                self.assertEqual(result[0] != edited, bool(a | b))

    def test_longer_carrier(self):
        for a, b in product(range(2), repeat=2):
            replay(45, a, b, "python")

    def test_domain(self):
        for args in ((1, 0, 1), (4, -1, 1), (7, 1, 2)):
            with self.assertRaises(ValueError):
                install(*args)

    def test_third_label(self):
        for a, b, c in product(range(2), repeat=3):
            m = 3
            x, y = install(m, a, b, 0), install(m, a, b, c)
            self.assertEqual(len(y.data), 78 * m + 78)
            sites = [x.start + i for i, z in enumerate(y.data) if z != x.data[i]]
            self.assertEqual(sites, c * [-68 * m - 36, -68 * m - 35])
            cascade(m, a, b, c, scalar=True)
            cascade(13, a, b, c, "python")
