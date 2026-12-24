import unittest
from itertools import product

from research.coupler.stripe_relay.coupler_stripe_relay import barrier, compare_at, replay


class RelayTests(unittest.TestCase):
    def test_every_comparison(self):
        for a, b, x, y in product(range(3), range(3), range(2), range(2)):
            with self.subTest(a=a, b=b, x=x, y=y):
                _, t, _, _, _ = compare_at(a, b, x, y)
                self.assertEqual(t, 12+6*min(a, b))

    def test_parallel(self):
        text = "2000300102000000003001"
        _, a = replay(text, False, backend="python")
        _, b = replay(text, True)
        self.assertEqual(a, b)
        self.assertGreaterEqual(len(a), 10)

    def test_barrier(self):
        for pair, gap in product(range(4), [1, 4, 13]):
            self.assertEqual(barrier(pair, gap), (pair < 2, pair == 0))

    def test_long_gap(self):
        _, t, y, z, _ = compare_at(166, 175, 0, 1, dense=False)
        self.assertEqual((t, y, z), (1008, 1, 0))
