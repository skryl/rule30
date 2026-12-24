import unittest
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_fork import (
    initial, replay,
)
from research.general.orbits.orbits import EXE


class SelectBankVoteForkTests(unittest.TestCase):
    def test_finite_inputs(self):
        for c, v in product(range(2), repeat=2):
            row = initial(c, v, 13)
            self.assertEqual((row[-7], row[-13]), (c, v))
            self.assertEqual(sum(row[i] for i in range(-16, 0)), c+v)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the four long trajectories")
    def test_selection(self):
        _, rows = replay()
        self.assertEqual([d.tick for d in rows[0, 0]], [16384, 81920])
        self.assertEqual(rows[1, 0], rows[1, 1])
        self.assertEqual([d.depth for d in rows[1, 1]], [9, 9])
        self.assertEqual([d.depth for d in rows[0, 0]], [11, 11])
        self.assertTrue(all(x.immediate != y.immediate for x, y in zip(rows[0, 0], rows[0, 1])))
