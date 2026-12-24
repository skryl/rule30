"""Bounded branch controls, single meetings and phase-free returns."""

from itertools import product
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_junction import (
    View, constants, expected, observe, plan, plus, trial,
)


class TestJunction(TestCase):
    def test_lanes(self):
        for g, d in [(2, 1), (2, 2), (3, 2), (55844732, 4314)]:
            for first, a, z, w in product((False, True), (None, 0, g-1), (1, g), (0, 1, g-1)):
                path, start, lead, chase = constants(g, d, first, a, z, w)
                p = View(0, 0)
                for hop in path:
                    p = plus(p, hop)
                self.assertEqual(p, start)
                self.assertNotEqual(lead, chase)
                for ray in (start, lead, chase):
                    self.assertLessEqual(ray.rays, 2*ray.time)

    def test_visits(self):
        for g, lines in [
            (2, (None, (0, 1))), (3, ((1, 0), None)), (4, ((1, 2), (2, 1))),
            (7, ((2, 2), (0, 1), None)), (8, ((4, 0), (3, 3), (1, 1))),
        ]:
            lanes = (None, *range(g))
            for first, i in product((False, True), range(12)):
                cells, target = plan(g, lines, i, first, lanes, 5)
                self.assertEqual(trial(g, len(lines), first, lanes, cells.pop, 5), target)
                self.assertFalse(cells)

    def test_displacement(self):
        g, i = 2, 1
        lanes = (None, 0)
        for first in (False, True):
            shots = []
            for b in (0, 1):
                cells, aim, _ = expected(g, (None, (0, b)), i, first, lanes)
                result = observe(g, 2, first, lanes, cells.pop)
                self.assertEqual(result, aim)
                shots.append(result)
            x, y = shots
            self.assertEqual((x.lane, x.z, x.w), (0, 1, 0))
            self.assertEqual((y.lane, y.z, y.w), (0, 1, 1))
            self.assertEqual(x.endpoint.rays, y.endpoint.rays)
            self.assertEqual(x.endpoint.time-y.endpoint.time, 30)

    def test_charge(self):
        cells, shot, n = expected(6, ((2, 0), (2, 1), (2, 0)), 5, True, (2, None))
        self.assertEqual((shot.lane, shot.z, shot.w, n), (2, 5, 0, 2))
        self.assertEqual(observe(6, 3, True, (2, None), cells.pop), shot)
        self.assertFalse(cells)


if __name__ == "__main__":
    main()
