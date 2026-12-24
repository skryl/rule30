"""Finite controls and independent checks for the charged boundary."""

from itertools import product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged import (
    View, bank, expected, observe, plus,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_route import (
    endpoint, restart, trial,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_wall import (
    Boundary,
)


class ChargedBoundary(TestCase):
    def test_motion(self):
        for b in (0, 1):
            wall = Boundary.load(4, ((0, b), None), 3)
            start = last = wall.last_on(0)
            for t in range(1, 30855*4*4+1):
                x = wall.last_on(t)
                self.assertIn(last-x, (0, 1))
                last = x
            self.assertEqual(start-last, 14424*4*4)

    def test_phase(self):
        g = 12
        rows = (None, (4, 2), (1, 3))
        first = Boundary.load(g, rows, 0)
        for i in (1, 57, 10**55):
            wall = Boundary.load(g, rows, i)
            for t in (0, 99, wall.delay-1, wall.delay, 10**64):
                self.assertEqual(wall.last_on(t), first.last_on(t-wall.delay)+wall.delay)
                self.assertEqual(wall.last_on(t+30855*g*6), wall.last_on(t)-14424*g*6)

    def test_changed_payment(self):
        for b, t in [(0, 987360), (1, 1974585)]:
            wall = Boundary.load(4, ((0, b), None), 0)
            self.assertEqual(wall.read((187410, -87230, 1)), b)
            point, stops = trial(4, 2, wall.read)
            self.assertEqual((point.time, stops), (t, bool(b)))

    def test_all_queries(self):
        for d, i in product(range(1, 7), range(32)):
            lines = tuple(None if k == 1 else (k % 4, 6-k) for k in range(d))
            g = max(bank(lines))+1
            wall = Boundary.load(g, lines, i)
            cells, target = expected(g, lines, i)
            self.assertEqual({p: wall.read(p) for p in cells}, cells)
            self.assertEqual(observe(g, d, wall.read), target)

    def test_repeated_returns(self):
        for lines in [((1, 1),), ((3, 1), (0, 5)), ((0, 1), None), (None,)]:
            g, d = max(bank(lines))+1, len(lines)
            wall = Boundary.load(g, lines, 0)
            origin, i = View(0, 0), 0
            for _ in range(24):
                events = observe(g, d, wall.read, origin)
                cells, target = expected(g, lines, i, origin)
                self.assertEqual(events, target)
                self.assertEqual({p: wall.read(p) for p in cells}, cells)
                q, r = divmod(i, d)
                a, b = lines[r] or (d, r)
                nxt = a*q+b
                p = restart(g, d, events, origin)
                self.assertEqual(p, plus(origin, endpoint(g, d, i, nxt)))
                origin, i = p, nxt

    def test_bad_inputs(self):
        for args in [(1, ((0, 1),), 0), (3, (), 0), (4, (None,), -1)]:
            with self.assertRaises(ValueError):
                Boundary.load(*args)
        with self.assertRaises(ValueError):
            Boundary.load(3, (None,), 0).read((0, 0, 2))
