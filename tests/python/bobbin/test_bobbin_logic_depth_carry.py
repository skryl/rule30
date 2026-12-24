"""Replay stored-answer return and the two-tick controlled toggle."""

from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_depth_carry import (
    Address, check, locate, replay, seed,
)


class DepthCarryTests(TestCase):
    def test_geometry(self):
        self.assertEqual(seed(0, 0), "110000000100000001000000110010110011111")
        self.assertEqual(locate(0, 0, 0), Address(8192, 7, 0, 0, 0))
        self.assertEqual(locate(0, 0, 1), Address(16384, 8, 1, 1, 1))
        self.assertEqual(locate(1, 0, 1), Address(16384, 11, 0, 1, 1))

    def test_return(self):
        _, report = replay(0, 0, 0, visits=(0, 1, 16, 17))
        self.assertEqual(report, ((1, 1, 1, 1), (0, 0, 1, 0))*2)

    def test_full_input_tables(self):
        for a in (0, 1):
            _, place, _ = check(a, 0, 1, (0, 1))
            self.assertEqual(place.delay, 1-a)
            self.assertEqual(place.rounds, 1+a)

    def test_errors(self):
        for bad in ((0, 0, -1), (0, 2, 0), (0, 0, 0, (1, 0, 0)),
                    (1, 0, 0, (0, 1, 1, 0), (1, 0))):
            with self.assertRaises(ValueError):
                replay(*bad)
