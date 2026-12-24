"""Check contact composition and later alarms across arbitrary phases."""

from itertools import product
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_balanced import (
    View, expected, observe,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_balanced_route import (
    endpoint, plan, plus, restart, trial,
)


class TestBalancedRoute(TestCase):
    def test_returns(self):
        for b in range(2):
            cells, point, stop = plan(3, ((0, b), None), 0)
            self.assertEqual(point.time, (740580, 1481145)[b])
            self.assertEqual(stop, bool(b))
            self.assertEqual(trial(3, 2, cells.pop), (point, stop))
            self.assertFalse(cells)

    def test_general(self):
        for d, a, b, i in product((1, 2, 3, 5), (0, 1, 4), (0, 1, 3), range(10)):
            g = max(2, a+2, d*(d-1)+1, a*(d-1)+1, d*(b-1)+2)
            lines = tuple(None if r == 2 else (a, b) for r in range(d))
            cells, point, stop = plan(g, lines, i)
            self.assertEqual(trial(g, d, cells.pop), (point, stop))
            self.assertFalse(cells)

    def test_second_return(self):
        g, lines = 7, ((3, 1), (2, 2), (1, 0))
        i = 7
        origin = View(0, 0)
        for _ in range(100):
            q, r = divmod(i, 3)
            a, b = lines[r]
            n = a*q+b
            cells, _ = expected(g, lines, i, origin)
            event = observe(g, 3, cells.pop, origin)
            self.assertFalse(cells)
            point = restart(g, 3, event, origin)
            self.assertEqual(point, plus(origin, endpoint(g, 3, i, n)))
            i, origin = n, point


if __name__ == "__main__":
    main()
