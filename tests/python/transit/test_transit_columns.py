from itertools import product
from math import gcd
import unittest

from research.general.transitivity.transit import cycle
from research.transit.columns.transit_columns import capacity, cycle_counts, report


class TestTransitColumns(unittest.TestCase):
    def test_no_runs(self):
        for m in range(7):
            for n in range(10):
                words = ("".join(bits) for bits in product("01", repeat=n))
                self.assertEqual(capacity(m, n), sum("0" * m not in w for w in words))
            self.assertEqual(capacity(m, m) + 1, 1 << m)

    def test_varying_exclusions(self):
        for m, n in [(1, 5), (2, 6), (3, 5)]:
            patterns = list(product("01", repeat=m))
            words = list(product("01", repeat=n))
            for test in product(patterns, repeat=n + 1 - m):
                allowed = sum(
                    all(w[j : j + m] != u for j, u in enumerate(test)) for w in words
                )
                self.assertLessEqual(allowed, capacity(m, n))

    def test_column_parity(self):
        for k in range(3, 13):
            for seed, p, q, parities in cycle_counts(k):
                states = cycle(k, seed)
                self.assertEqual(len(states), p)
                self.assertEqual(p, q * gcd(p, k))
                for j in range(k):
                    zeros = sum(1 - (states[(j + k * t) % p] & 1) for t in range(q))
                    self.assertEqual(zeros % 2, parities[j % len(parities)])

    def test_examples(self):
        self.assertEqual(report(9), (4, 400, 512))
        self.assertEqual(report(11), (6, 1839, 108))
        self.assertEqual(report(16), (10, 15045, 54781))


if __name__ == "__main__":
    unittest.main()
