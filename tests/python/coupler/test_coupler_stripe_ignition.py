import unittest
from itertools import product

from research.coupler.stripe_ignition.coupler_stripe_ignition import decode, field, replay


class IgnitionTests(unittest.TestCase):
    def test_all_loads_and_exits(self):
        for v, d, q in product(range(2), repeat=3):
            with self.subTest(v=v, d=d, q=q):
                _, frames, log = replay(v, d, q)
                self.assertEqual({p for _, _, p in log},
                                 {"high", "ready", "clear"} if d or q else set())
                if d or q:
                    fuel = 196+((10-2*v) if d and q else 3)
                    self.assertIsNone(decode(v, frames[-1][1], fuel-1))
                else:
                    self.assertIsNone(decode(v, frames[-1][1], 64))

    def test_enclosed(self):
        for v, d, q in product(range(2), repeat=3):
            _, frames, log = replay(v, d, q, 64, backend="python")
            self.assertEqual(replay(v, d, q, 64, enclosed=True)[1:], (frames, log))

    def test_constraints(self):
        with self.assertRaises(ValueError):
            field(0, 0, 2)
        with self.assertRaises(ValueError):
            replay(0, 1, 0, ticks=11000, enclosed=True)
