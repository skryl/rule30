"""Geometry tests for the observed continuation, independent of native replay."""

from itertools import product
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged import (
    View, bank, expected, observe, plus,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_route import (
    endpoint, plan, restart, trial,
)


class TestChargedRoute(TestCase):
    def test_changed_payment(self):
        goals = [(View(987360, 1448928), False), (View(1974585, 2897856), True)]
        for b in (0, 1):
            cells, point, stop = plan(4, ((0, b), None), 0)
            self.assertEqual((point, stop), goals[b])
            self.assertEqual(trial(4, 2, cells.pop), goals[b])
            self.assertFalse(cells)

    def test_all_residues(self):
        for d, a, b in product((1, 2, 3, 7), (0, 1, 2, 5), (0, 1, 3)):
            lines = tuple(None if r % 3 == 2 else (a, b) for r in range(d))
            g = max(bank(lines))+1
            for i in range(3*d):
                cells, point, stop = plan(g, lines, i)
                self.assertEqual(trial(g, d, cells.pop), (point, stop))
                self.assertFalse(cells)

    def test_whole_period_and_remaining_front(self):
        for g, d, i, n in product((2, 11), (1, 2, 7), (0, 13, 1000), (0, 1, 11, 3001)):
            p = endpoint(g, d, i, n)
            periods, leftover = divmod(p.rays, 45279*g*2*d)
            self.assertEqual(leftover, 0)
            gain = g*2*d*periods
            delay, phase = divmod(p.time-30840*gain, 15)
            self.assertEqual(phase, 0)
            self.assertGreater(delay, 0)
            self.assertEqual((2*g+1)*i+gain-delay, (2*g+1)*n)

    def test_unbounded_progress(self):
        # The same table grows i by one. No sample index is passed to
        # the observer or held between returns.
        g, lines = 3, ((1, 1),)
        origin = View(0, 0)
        for i in range(32):
            cells, _ = expected(g, lines, i, origin)
            events = observe(g, 1, cells.pop, origin)
            point = restart(g, 1, events, origin)
            self.assertEqual(point, plus(origin, endpoint(g, 1, i, i+1)))
            self.assertGreater(point.time, events.low.time)
            self.assertFalse(cells)
            origin = point


if __name__ == "__main__":
    main()
