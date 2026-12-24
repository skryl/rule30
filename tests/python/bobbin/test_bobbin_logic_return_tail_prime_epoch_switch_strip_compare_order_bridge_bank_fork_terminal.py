"""Check the two literal gates and the periodic-column recurrence."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal as route


class StripCompareOrderBridgeBankForkTerminalTest(TestCase):
    def test_column(self):
        for a, b in ((0, 0xffff), (0x33a7, 0x9ca1), (0x18b6, 1), (0, 0x7476)):
            z = route.column(a, b)
            for t in range(16):
                self.assertEqual((z >> ((t+1) % 16)) & 1,
                                 ((a ^ (b | z)) >> t) & 1)
        self.assertEqual(route.outlet(0x4e4d), (0x7476, 0x8b89))
        self.assertEqual(route.outlet(0x257c), (0x39a8, 0xc657))
        with self.assertRaises(ValueError):
            route.outlet(0x33a7)
        with self.assertRaises(ValueError):
            route.column(0, 0)

    def test_literals_and_gates(self):
        # Only the short past cones are needed for these two short readings.
        # The standalone replay additionally builds and evolves the full patches.
        for pins in product(range(2), repeat=4):
            a, b, c, d = pins
            for j, t, value, patch, pair in (
                (route.FIRST, 3, 1-(a | b), "1010001", slice(0, 2)),
                (route.SECOND, 8, c & d, "00011111111010000", slice(2, 4)),
            ):
                offsets = [k-j+2*t for k in route.PINS[pair]]
                row = route.place(patch, offsets, pins[pair])
                self.assertEqual(tuple(row[i] for i in offsets), pins[pair])
                self.assertEqual(list(row.cone(t, t, t))[-1], (value,))
            self.assertEqual(route.target(*pins),
                             527724 if a or b else 645655 if c and d else 634886)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            route.place("0", (0,), ())
        with self.assertRaises(ValueError):
            route.place("0", (0,), (2,))
