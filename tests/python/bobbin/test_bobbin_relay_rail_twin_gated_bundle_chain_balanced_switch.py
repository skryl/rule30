"""Check all command outputs in parallel and their return contacts."""

from itertools import product
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_balanced_switch import (
    View, expected, observe, panel, plan, plus, switches, tap, trial, wire,
)


class TestBalancedSwitch(TestCase):
    def test_six(self):
        self.assertEqual(panel(719), (None, 1438, 2157, 4314, 8628, 12942))
        for labels in (1, 2, 719):
            for a in panel(labels):
                g = labels*19+1
                lines = (None if a is None else (a, 0),)
                cells, target = expected(g, lines, 0, panel(labels), scan_only=True)
                self.assertEqual(sum(cells.values()), 5)
                self.assertEqual(switches(g, panel(labels), cells.pop), target)
                self.assertFalse(cells)

    def test_unselected_wires(self):
        for code in range(6):
            row = None if not code else (code-1, 0)
            lanes = (None, 0, 1, 2, 3, 4)
            cells, hit = expected(6, (row,), 0, lanes)
            for index, a in enumerate(lanes):
                self.assertEqual(cells[tap(plus(hit.gate, wire(6, a)))], int(index != code))
            self.assertEqual(observe(6, 1, lanes, cells.pop), hit)
            self.assertFalse(cells)

    def test_displacements(self):
        self.assertEqual(wire(3, None), View(63645, 93380))
        self.assertEqual(wire(3, 0), View(63645, 93379))
        self.assertEqual(wire(3, 1), View(78510, 115175))
        self.assertEqual(wire(3, 2), View(93375, 136971))

    def test_route(self):
        for d, a, b, i in product((1, 2, 3, 5), (0, 1, 4), (0, 1, 3), range(10)):
            g = max(5, a+2, d*(d-1)+1, a*(d-1)+1, d*(b-1)+2)
            lines = tuple(None if r == 2 else (a, b) for r in range(d))
            lanes = (None, 0, 1, 4)
            cells, target = plan(g, lines, i, lanes)
            self.assertEqual(trial(g, d, lanes, cells.pop), target)
            self.assertFalse(cells)


if __name__ == "__main__":
    main()
