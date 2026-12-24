import unittest
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_relay import replay
from research.general.orbits.orbits import EXE


class SelectBankRelayTests(unittest.TestCase):
    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the two transfers")
    def test_one_trajectory(self):
        _, runs = replay()
        self.assertEqual(len(runs), 16)
        words = set(product(range(2), repeat=3))
        for k in range(9):
            self.assertEqual({r.bits for r in runs[k:k+8]}, words)
        for p, q in zip(runs, runs[8:]):
            self.assertEqual((p.bits, p.spans, p.output), (q.bits, q.spans, q.output))
            self.assertEqual((q.tick-p.tick, q.first-p.first, q.second-p.second), (32, 32, 32))
        self.assertEqual({r.spans for r in runs}, {(2, 3), (2, 2), (4, 2), (4, 5)})
        self.assertTrue(any(a.second == b.second for a, b in zip(runs, runs[1:])))
        for r in runs:
            a, b, c = r.bits
            self.assertEqual(r.middle, int(a == b))
            self.assertEqual(r.output, c ^ int(bool(a or b)))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(low=(1,))
        with self.assertRaises(ValueError):
            replay(rounds=0)
