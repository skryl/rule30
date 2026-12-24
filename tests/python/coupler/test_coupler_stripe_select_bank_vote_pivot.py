import unittest
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_pivot import (
    gate_inputs, increment, replay,
)
from research.general.orbits.orbits import EXE, sample


class SelectBankVotePivotTests(unittest.TestCase):
    def test_increment(self):
        for b, c, d in product(range(2), repeat=3):
            _, (start, end) = sample(gate_inputs(b, c, d), [(0, -14, 3), (17, 3, 3)], "python")
            self.assertEqual(start, f"{d}{c}{b}")
            self.assertEqual(end, increment(start))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the three long trajectories")
    def test_alternating_addresses(self):
        _, (base, loaded, changed) = replay()
        self.assertEqual([d.tick for d in base], [65536, 131072])
        self.assertEqual([d.depth for d in base], [15, 17])
        self.assertEqual([d.immediate for d in base], [True, False])
        self.assertEqual([d.immediate for d in changed], [False, True])
        self.assertEqual(base[0], loaded[0])
        self.assertNotEqual(base[1].next_immediate, loaded[1].next_immediate)
