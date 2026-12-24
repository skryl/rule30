"""The signed reader can use periodic motion and one fixed spatial shape."""

from itertools import product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged import (
    View, bank, plus,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_dual import (
    expected, observe,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_dual_route import (
    endpoint, restart, trial,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_silhouette import (
    Shape, advance, offset, slot,
)


class Silhouette(TestCase):
    def test_single_records(self):
        for d, b in product(range(4), range(3)):
            length = 14850+1140*d+15*(not b)
            trace = [advance(d, b, t) for t in range(length+1)]
            self.assertEqual(trace[0], 0)
            self.assertEqual(trace[-1], 21796+1687*d)
            self.assertEqual({y-x for x, y in zip(trace, trace[1:])}, {1, 2})
            stop = 780+15*(not b)
            self.assertEqual(trace[stop], 1120)
            self.assertEqual(trace[stop+5], 1125 if b else 1130)

    def test_packed_records(self):
        for g in (1, 2, 5, 12):
            for w in range(g):
                base = t = rear = 0
                for r in range(2*g):
                    self.assertEqual(offset(g, w, r), t)
                    d = g if r == w else 0
                    ticks = 14850+1140*d+15*(not rear)
                    for j in (0, 780, 785, 795, 800, ticks-1):
                        self.assertEqual(slot(g, w, t+j), base+advance(d, rear, j))
                    t += ticks
                    base += 21796+1687*d
                    rear = rear-1 if rear else d
                self.assertEqual((t, base, rear), (30855*g, 45279*g, 0))

    def test_sign_is_the_detached_point(self):
        for b, t in [(0, 987360), (1, 1974585)]:
            shape = Shape.load(4, ((0, b), None), 0)
            self.assertEqual(shape.read((232770, -108378, 1)), 0)
            self.assertEqual(shape.read((232775, -108372, 1)), b)
            self.assertEqual(shape.edge(232775)+7, -108372 if b else -108377)
            p, stops = trial(4, 2, shape.read)
            self.assertEqual((p.time, stops), (t, bool(b)))

    def test_initial_phase_and_fixed_shape(self):
        g, rows = 5, ((3, 1), (3, 0))
        baseline = Shape.load(g, rows, 0)
        for i in (0, 1, 99, 10**50):
            shape = Shape.load(g, rows, i)
            for t in (0, 2820, shape.delay, 10**60):
                x = shape.edge(t)
                self.assertEqual(x, shape.delay+baseline.edge(t-shape.delay))
                self.assertEqual(shape.edge(t+30855*g*4), x-14424*g*4)
                self.assertEqual([shape.read((t, x+j, 1)) for j in range(-1, 9)],
                                 [1, 1, 0, 0, 0, 0, 0, 0, 1, 0])

    def test_payment_and_opcode(self):
        for d in (1, 2, 4, 7):
            lines = tuple(None if q == 2 else (q % 3, q % 4) for q in range(d))
            g = max(2*d, 1+max(bank(lines)))
            for i in range(3*d+1):
                wall = Shape.load(g, lines, i)
                cells, event = expected(g, lines, i)
                self.assertEqual({p: wall.read(p) for p in cells}, cells)
                self.assertEqual(observe(g, d, wall.read), event)

    def test_changing_signs(self):
        shape = Shape.load(5, ((3, 1), (3, 0)), 4)
        i = 4
        origin = View(0, 0)
        for _ in range(12):
            event = observe(5, 2, shape.read, origin)
            self.assertEqual((event.opcode, event.sign), (5, 1-i % 2))
            n = 3*(i//2)+1-i % 2
            self.assertGreater(n, i)
            p = restart(5, 2, event, origin)
            self.assertEqual(p, plus(origin, endpoint(5, 2, i, n)))
            origin, i = p, n

    def test_errors(self):
        with self.assertRaises(ValueError):
            Shape.load(3, ((0, 0), None), 0)
        with self.assertRaises(ValueError):
            Shape.load(4, ((0, 0), None), 0).read((1, 2, 3))
