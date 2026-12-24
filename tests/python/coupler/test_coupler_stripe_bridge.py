import unittest

from research.coupler.stripe_abacus.coupler_stripe_abacus import install as direct
from research.coupler.stripe_bridge.coupler_stripe_bridge import audit, install, replay


class BridgeTests(unittest.TestCase):
    def test_codebook(self):
        for width in (3, 4):
            for a in range(1 << width):
                self.assertEqual(install(a, a%3, width), direct(a, a%3, width))

    def test_coverage(self):
        for width, b in ((3, 0), (3, 4), (4, 3)):
            _, weights = audit(width, b)
            self.assertEqual(len(weights), width)
            self.assertTrue(all(weight%2 == 1 for weight in weights))

    def test_same_sum(self):
        for a, b in ((1, 4), (7, 2), (9, 10)):
            x = replay(a, b, 4)
            y = replay(a+b, 0, 4, backend="python")
            self.assertEqual(x[1:4], y[1:4])

    def test_inputs(self):
        with self.assertRaises(ValueError):
            install(1, -1, 4)
        with self.assertRaises(ValueError):
            install(4, 1, 6)
