"""Short returns with the independently identified tap positions."""
from unittest import TestCase

from research.queue_veto.dual.queue_veto_dual import PINS, check, compile_row


class Dual(TestCase):
    def test_all_heads(self):
        for label, pin in PINS.items():
            _, found, lag, hit = check(label)
            self.assertEqual((found, lag), (pin, (1-pin)//2))
            self.assertEqual(hit, None if label.count("1") % 2
                             else {1: 7351, 2: 9431}[len(label)])

    def test_both_lanes(self):
        self.assertEqual(check("0", "python")[1:], (-22, 11, 7351))
        self.assertEqual(check("11", "python")[1:], (-49, 25, 9431))

    def test_geometry(self):
        a, b = compile_row("00"), compile_row("11")
        self.assertEqual(a[1:], b[1:])
        self.assertEqual(len(a[0].data), len(b[0].data))
        self.assertEqual(a[0].start, b[0].start)
        with self.assertRaises(ValueError):
            compile_row("a")
        with self.assertRaises(ValueError):
            compile_row("1", 0)
