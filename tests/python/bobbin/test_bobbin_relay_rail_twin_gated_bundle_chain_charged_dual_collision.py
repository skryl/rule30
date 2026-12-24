"""Independent tests of two successive guard samples and marker contacts."""

from itertools import product
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged import bank
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_dual_collision import (
    View, expected, observe, plan, trial,
)


def gate(trits):
    # Carry 2 is a high nearest input, carry 1 a high second input.
    # Nine steps determine the full proximal cone of the final pair.
    x = 0x6161AED09AFE96204D4CA267CA4F5767901EB87CBDDBEE1DF
    for t in range(15):
        old = (x << 2) | (int(trits[t]) if t < len(trits) else 0)
        x ^= old | (old >> 1)
    near, far, third = (int(bool(x & (1 << k))) for k in (13, 14, 12))
    return far, far ^ (near | third)


class TestCollision(TestCase):
    def test_primitive(self):
        self.assertEqual(gate("212012121"), (1, 0))
        self.assertEqual(gate("012200212"), (0, 1))
        self.assertEqual(gate("012201212"), (1, 1))

    def test_delay(self):
        for b in range(2):
            cells, hit = expected(4, ((0, b), None), 0)
            self.assertEqual(hit.strike, View(232786, 341571))
            self.assertEqual(cells[(232755, -108408, 1)], 1)
            self.assertEqual(cells[(232756, -108407, 1)], 0)
            self.assertEqual(cells[(232785, -108378, 1)], b)
            self.assertEqual(cells[(232786, -108377, 1)], 1)
            self.assertEqual(observe(4, 2, cells.pop), hit)
            self.assertFalse(cells)

    def test_terminal_pair(self):
        for b in range(2):
            windows, point, stop = plan(4, ((0, b), None), 0)
            self.assertEqual(trial(4, 2, windows.pop), (point, stop))
            self.assertEqual(stop, bool(b))
            self.assertFalse(windows)

    def test_routes(self):
        for d, a, b, i in product((1, 2, 3), (0, 1, 4), (0, 1, 3), range(6)):
            lines = tuple(None if r == 2 else (a, b) for r in range(d))
            g = max(2*d, max(bank(lines))+1)
            cells, point, stop = plan(g, lines, i)
            self.assertEqual(trial(g, d, cells.pop), (point, stop))
            self.assertFalse(cells)


if __name__ == "__main__":
    main()
