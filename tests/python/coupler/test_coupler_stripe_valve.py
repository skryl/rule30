import unittest
from itertools import product

from research.coupler.stripe_valve.coupler_stripe_valve import device, exhaustive, trace


class ValveTests(unittest.TestCase):
    def test_exhaustive(self):
        _, phases = exhaustive()
        self.assertEqual(set(phases), set(product(range(2), repeat=3)))
        self.assertEqual(set(phases.values()), set(range(8)))

    def test_independent_python(self):
        for v in range(2):
            _, rays, writes = trace(3, v, 1, 1, backend="python")
            self.assertEqual(rays[0][:2], "11")
            self.assertEqual(set(writes), {1} if v else {0, 2})

    def test_mode(self):
        for bits in [(2, 0, 0), (0, -1, 0), (1, 0, 2)]:
            with self.assertRaises(ValueError):
                device(0, *bits, 3)
