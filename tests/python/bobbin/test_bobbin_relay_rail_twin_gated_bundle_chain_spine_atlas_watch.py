"""Check the fixed-line horizon and an independent change of coordinates."""

from itertools import product
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_spine import beam
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_spine_atlas_watch import (
    first_difference, limits, scan,
)


class WatchTest(TestCase):
    def test_margin(self):
        for g, d in ((6, 2), (30, 4), (1191078146, 4314)):
            for r, n in product((0, 1, 15, 181116*g*d, 10**25), (1, 7, 719)):
                dt, width, start, bound = limits(g, d, r, n)
                self.assertEqual((dt, width), beam(g, d))
                m = 2+r//width
                self.assertLess(r+dt, beam(g, m*d).rays)
                credit = (5*g-1)*d*(start-m)
                paid = (5*g-2)*d*start+8224*g*d*m
                self.assertEqual(credit, paid)
                self.assertEqual(bound, beam(g, d*(start+n)).time)

    def test_window(self):
        for k, phase in product(range(5), (0, 1, 99)):
            t, x, w = scan(6, 2, k, phase, 23, 56)
            at = beam(6, 2*k)
            self.assertEqual(t, at.time+phase)
            self.assertEqual(x+23, 408+at.time-at.rays)
            self.assertEqual(w, 79)

    def test_differences(self):
        self.assertIsNone(first_difference("110", "110"))
        self.assertEqual(first_difference("110", "111"), 2)
        self.assertEqual(first_difference("01", "11"), 0)
        with self.assertRaises(ValueError):
            first_difference("0", "00")

    def test_invalid(self):
        for params in ((1, 1, 0), (2, 3, 0), (3, 1, -1), (6, 2, 1, 0)):
            with self.assertRaises(ValueError):
                limits(*params)
        with self.assertRaises(ValueError):
            scan(6, 2, 0, beam(6, 2).time, 1, 1)


if __name__ == "__main__":
    main()
