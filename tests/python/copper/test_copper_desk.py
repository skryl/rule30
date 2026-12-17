from itertools import product
from unittest import TestCase

from research.copper.desk.copper_desk import field, replay
from research.copper.loom.copper_loom import base

DIGITS = ("00", "01", "10", "11")


class TestDesk(TestCase):
    def test_independent(self):
        reference = field("00", "00")
        for a, b, sites in [
            ("10", "00", {11}), ("01", "00", {18, 20}),
            ("00", "10", {14, 15}), ("00", "01", {17, 21}),
        ]:
            r = field(a, b)
            changed = {i-base(1) for i in range(len(r.data)) if r[i] != reference[i]}
            self.assertEqual(changed, sites)
            self.assertEqual((r.left, r.right), (reference.left, reference.right))

    def test_all(self):
        for left, right in product(DIGITS, repeat=2):
            r = replay(left, right, backend="python")
            self.assertEqual(r.first is not None, left == right)
            self.assertEqual(r.empty_command is not None, left == right)
            if left[0] != right[0]:
                self.assertIsNone(r.diagnostic)
            elif left[1]+right[1] == "00":
                self.assertEqual(r.diagnostic, r.first)
            else:
                self.assertNotEqual(r.diagnostic is None, r.first is None)

    def test_delay(self):
        for k in (1, 2, 3):
            for left, right in product(DIGITS, repeat=2):
                r = replay(left, right, k)
                if left == right:
                    self.assertEqual(r.first, 50+572*k+11*int(left[1]))
                else:
                    self.assertIsNone(r.first)
                if left[0] == right[0] and left[1] != right[1]:
                    self.assertEqual(r.diagnostic, 61+572*k+11*int(left[0]))

    def test_bounds(self):
        with self.assertRaises(ValueError):
            field("1", "11")
        with self.assertRaises(ValueError):
            field("00", "00", 0)
