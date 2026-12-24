"""Independent arithmetic windows and marker scheduling for signed payments."""

from itertools import product
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged import bank
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_dual import (
    View, expected, observe, plus, tap,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_dual_route import (
    endpoint, plan, restart, trial,
)


class TestChargedSigned(TestCase):
    def test_only_sign_differs(self):
        pair = [expected(4, ((0, b), None), 0) for b in (0, 1)]
        old, new = [entry[0] for entry in pair]
        self.assertEqual(old.keys(), new.keys())
        self.assertEqual([p for p in old if old[p] != new[p]], [(232775, -108372, 1)])
        for b, (cells, target) in enumerate(pair):
            self.assertEqual(target.low, View(232770, 341556))
            self.assertEqual(cells[tap(target.low)], 0)
            self.assertEqual(target.release, View(232776+30*b, 341556))
            self.assertEqual(observe(4, 2, cells.pop), target)
            self.assertFalse(cells)

    def test_termination(self):
        for b in (0, 1):
            cells, goal, stop = plan(4, ((0, b), None), 0)
            self.assertEqual(stop, bool(b))
            self.assertEqual(trial(4, 2, cells.pop), (goal, stop))
            self.assertFalse(cells)

    def test_changed_sign_at_arbitrary_quotients(self):
        # The entire query coordinates and pulse train still coincide
        # for payments zero and one on an unbounded affine line.
        for d, q in product((1, 2, 3), (0, 1, 11, 100)):
            for r in range(d):
                g = 2*d+2
                left, a = expected(g, ((1, 0),)*d, d*q+r)
                right, b = expected(g, ((1, 1),)*d, d*q+r)
                self.assertEqual(set(left), set(right))
                self.assertEqual(sum(left[p] != right[p] for p in left), 1)
                self.assertEqual(a.low, b.low)
                self.assertEqual(b.release, plus(a.release, View(15*d, 0)))

    def test_signed_return(self):
        origin = View(531, 854)
        for d, a, b, q in product((1, 2, 5), (0, 2, 5), (0, 1, 3), (0, 1, 3)):
            lines = tuple((a, b) if r != 2 else None for r in range(d))
            g = max(max(bank(lines))+1, 2*d)
            for r in range(d):
                i = d*q+r
                cells, target = expected(g, lines, i, origin)
                events = observe(g, d, cells.pop, origin)
                point = restart(g, d, events, origin)
                out = a*q+b if lines[r] else i
                self.assertEqual(target, events)
                self.assertEqual(point, plus(origin, endpoint(g, d, i, out)))
                self.assertFalse(cells)

    def test_short_width(self):
        with self.assertRaises(ValueError):
            observe(3, 2, None)


if __name__ == "__main__":
    main()
