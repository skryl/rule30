"""Check three independent input bits and raw reports at the skipped marker."""

import unittest
from itertools import product

from research.coupler.stripe_select import coupler_stripe_rise_relay as relay
from research.general.orbits.orbits import EXE, cone


class Relay(unittest.TestCase):
    def test_literal_layout(self):
        for e in range(2):
            g = relay.Setup(2, 19, e)
            for u, z, y in product(range(2), repeat=3):
                row = g.load(u, z, y)
                self.assertEqual(cone(row, -23, -18), f"00{y}{z}{u}")
                self.assertEqual(cone(row, 0, 1), str(1-e))
                self.assertEqual(cone(row, 31, 35), "1000")

    def test_invalid(self):
        with self.assertRaises(ValueError):
            relay.setup(0)
        with self.assertRaises(ValueError):
            relay.Setup(2, 19, 1).load(2, 0, 0)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast")
    def test_skip_required(self):
        with self.assertRaisesRegex(ValueError, "skip"):
            relay.setup(1)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast")
    def test_eight_inputs(self):
        _, gate = relay.verify(2)
        self.assertEqual(gate, relay.Setup(2, 19, 1))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast")
    def test_unshifted(self):
        g = relay.setup(4)
        self.assertEqual(g.phase, 0)
        _, trace, alarms = relay.replay(g, 1, 0, 0)
        self.assertEqual([p[2] for p in trace], [g.depth+1, g.depth]*4)
        self.assertTrue(alarms)
