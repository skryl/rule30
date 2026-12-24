import unittest
from itertools import product

from research.coupler.stripe_abacus.coupler_stripe_abacus import (
    TAPS, install, register, replay,
)
from research.general.rule30.rule30 import Row


class AbacusTests(unittest.TestCase):
    def test_distance_only_places_the_same_operand(self):
        for a, b in product(range(16), range(6)):
            phases, inverse = register(4)
            field = install(a, b, 4)
            start = 2*b+3+b%2
            self.assertEqual(field.data[start-1:-1], phases[a])
            self.assertEqual(inverse["".join(str(field[start+k]) for k in TAPS)], a)
            self.assertEqual(field[1], b%2)
            self.assertEqual(field[len(field.data)+1], len(field.data)%2)

    def test_residues_and_overflow(self):
        for width in (3, 4):
            for a, b in product(range(1 << width), range(4)):
                result = replay(a, b, width)[1]
                self.assertEqual(result[-1], (a+b) % (1 << width))

    def test_two_taps_share_both_branch_times(self):
        for a, b in ((0, 7), (3, 12), (5, 29), (7, 58)):
            low = replay(a, b)[1]
            high = replay(a+8, b)[1]
            self.assertEqual(low[:-1], high[:-1])
            self.assertNotEqual(low[-1], high[-1])

    def test_independent_switch_for_every_causal_tail(self):
        for pin, suffix in product(range(2), range(64)):
            arm = "1100"+str(pin)+format(suffix, "06b")
            field = Row(arm, start=1, left="10")
            delay = next(j for j, pair in enumerate(field.cone(1, 2, 9))
                         if pair == (0, 1))
            self.assertEqual(delay, 5+4*pin)

    def test_validation(self):
        with self.assertRaises(ValueError):
            install(0, -1, 4)
        with self.assertRaises(ValueError):
            register(5)
