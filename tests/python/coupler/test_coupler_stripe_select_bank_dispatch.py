import unittest
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_dispatch import (
    predict, replay, schedule, step,
)
from research.general.orbits.orbits import EXE


class SelectBankDispatchTests(unittest.TestCase):
    def test_fixed_transition(self):
        for v in product(range(2), repeat=3):
            a, b, c = v
            self.assertEqual(step(v), (1-a, b ^ (1-a), c ^ ((1-a) & b)))
            for load in range(4):
                elapsed = 31+(3-(load+31) % 4)
                plan, before = schedule(load, elapsed, requested=v[:2])
                _, after = schedule(load, elapsed+4, preset=plan.lower)
                self.assertEqual(tuple(v[i] ^ before[i] ^ after[i] for i in range(3)), step(v))

    def test_checks(self):
        with self.assertRaises(ValueError):
            predict((1, 0, 0, 0), 3)
        with self.assertRaises(ValueError):
            schedule(3, 32, requested=(2, 0))
        with self.assertRaises(ValueError):
            schedule(3, 32, requested=(0, 1), preset=(0, 1))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the compiled inputs")
    def test_top_pin(self):
        _, a, left = replay((1, 1), 0)
        _, b, right = replay((1, 1), 1)
        self.assertEqual(a, b)
        self.assertEqual(a.correction, 1)
        self.assertEqual(left[0].commands, (1, 1, 0))
        self.assertEqual(left[0].emissions, (880, 927, 107934))
        self.assertEqual(len(left), 17)
        for x, y in zip(left, right, strict=True):
            self.assertEqual(x.emissions, y.emissions)
            self.assertEqual(x.commands[:2], y.commands[:2])
            self.assertNotEqual(x.commands[2], y.commands[2])
