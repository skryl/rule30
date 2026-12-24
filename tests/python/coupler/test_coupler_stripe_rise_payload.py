"""Tests of physical reply, port, independent operand and observed timing."""

from itertools import product
import unittest

from research.coupler.stripe_select import coupler_stripe_rise_payload as payload
from research.coupler.stripe_select.coupler_stripe_rise_offset import EXE


class Payload(unittest.TestCase):
    def test_gap(self):
        self.assertEqual(payload.slot(15, 18), 17)
        self.assertEqual(payload.slot(19, 22), 21)
        self.assertEqual(payload.slot(30, 33), 31)
        for pair in ((14, 18), (19, 18), (15, 16), (18, 19), (33, 35)):
            with self.assertRaises(ValueError):
                payload.slot(*pair)

    def test_reject(self):
        with self.assertRaises(ValueError):
            payload.trials(-1)
        with self.assertRaises(RuntimeError):
            payload.trials(0, "python")

    @unittest.skipUnless(EXE.is_file(), "run make orbit_fast for physical checks")
    def test_physical(self):
        _, start, address, sign, alarm, table = payload.trials(0)
        self.assertEqual((start, address, sign, alarm), (131072, 17, 0, 524297))
        self.assertEqual(set(table), set(product(range(2), repeat=3)))
        for (r, w, z), v in table.items():
            if r:
                self.assertEqual((v.marker, v.payload, v.output), (17, 19, 1-z))
                self.assertEqual(v.reports, ((alarm, 17),))
            else:
                self.assertGreater(v.marker, 17)
                self.assertEqual(v.reports, ())
            self.assertEqual(v.payload == 19, bool(r or not w))
