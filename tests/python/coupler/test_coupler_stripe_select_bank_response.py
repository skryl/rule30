import unittest

from research.coupler.stripe_select.coupler_stripe_select_bank_response import (
    fires, inputs, replay,
)
from research.general.orbits.orbits import EXE


class SelectBankResponseTests(unittest.TestCase):
    def test_literal(self):
        pair, t = inputs(False)
        self.assertEqual(t, 0)
        self.assertEqual([i for i in range(-5, 150) if pair[0][i] != pair[1][i]], [30])
        report = replay(backend="python")
        self.assertEqual((report.source, report.receiver, report.date), (0, 118, 1026))
        self.assertEqual(report.waits, (1, 5))
        self.assertEqual(report.returns, (8, 16))
        self.assertEqual(report.changes, ((0, 1, 1, 0, 0, 1, 0, 1), (0, 1, 0, 1, 0, 1, 1, 0)))

    def test_marker_alone_does_not_pass(self):
        with self.assertRaises(AssertionError):
            fires(["000000", "000010", "000000", "000001"], 0)
        with self.assertRaises(ValueError):
            replay(rank=0)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the compiled inputs")
    def test_later_receiver(self):
        report = replay(compiled=True)
        self.assertEqual((report.source, report.receiver, report.date), (880, 118, 8194))
        self.assertEqual(report.waits, (1, 5))
        self.assertEqual(report.returns, (8, 16))
