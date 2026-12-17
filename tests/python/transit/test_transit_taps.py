from collections import Counter
from itertools import product
import unittest

from research.transit.actions.transit_actions import action_bits, clock_bits, rank, residue, unrank
from research.transit.taps.transit_taps import decisions, distribution, fastest, mean, periods, simulate


class TapsTest(unittest.TestCase):
    def test_full_law(self):
        for n in range(5):
            h = clock_bits(n)
            model = Counter(simulate(bits) for bits in product((0, 1), repeat=n))
            tables = [unrank(n, i << h) for i in range(1 << (action_bits(n) - h))]
            for initial in range(1 << n):
                actual = Counter(decisions(table, initial) for table in tables)
                self.assertEqual(set(model), set(actual))
                for word, count in model.items():
                    self.assertEqual(count * len(tables), actual[word] * (1 << n))

    def test_mean(self):
        for n in list(range(40)) + [64, 128, 256]:
            pop = distribution(n)
            self.assertEqual(sum(pop.values()), 1 << n)
            self.assertTrue(2 * n <= 5 * mean(n) <= 2 * n + 3)
            self.assertEqual(max(pop), (n + 2) // 2 if n else 0)

    def test_maximum(self):
        for n in range(10):
            table = fastest(n)
            self.assertEqual(unrank(n, rank(table)), table)
            self.assertEqual(residue(table), 0)
            for x in range(1 << n):
                self.assertEqual(periods(table, x)[-1], 1 << ((n + 2) // 2 if n else 0))

    def test_clock_needed(self):
        # A single tick at boundary 01 doubles the first three times.
        from research.transit.actions.transit_actions import scan
        self.assertEqual(decisions(scan(3, (1,)), 0), (1, 1, 1))
        self.assertEqual(simulate((1, 1, 1)), (1, 1, 0))
