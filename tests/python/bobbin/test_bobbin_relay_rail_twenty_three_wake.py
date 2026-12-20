from itertools import product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twenty_three_wake import (
    WEST, Result, contact, install, read, station,
)
from research.general.orbits.orbits import sample


class TestWake(TestCase):
    def compare(self, ops, carry, zero, reports=11, *, slow=False):
        modes = []
        for positive in (False, True):
            row = install(ops, carry, positive)
            modes.append(row)
            self.assertEqual((len(row.data) % 152, row.left, row.right), (106, WEST, "0"))
            pin = int(zero) ^ positive
            for trial in (False, True):
                high = pin ^ trial
                expected = Result(pin, str(1-high)*reports,
                                  tuple(high*j for j in range(1, reports+1)))
                self.assertEqual(read(row, ops, reports, trial=trial)[1], expected)
                if slow:
                    self.assertEqual(read(row, ops, reports, trial=trial,
                                          backend="python")[1], expected)

        # Sample the entire interval in which the initial patches can differ.
        t, site = contact(ops)
        left = min(row.start for row in modes)-t
        window = [(t, left, t-left+1)]
        a, b = (sample(row, window)[1][0] for row in modes)
        self.assertEqual([left+i for i, (x, y) in enumerate(zip(a, b, strict=True))
                          if x != y], [site])

    def test_plain(self):
        self.compare([], 0, True, reports=5, slow=True)

    def test_input_bit(self):
        ops = ["00+", "Z", "10+"]
        for positive in (False, True):
            a, b = (install(ops, c, positive) for c in (0, 1))
            self.assertEqual(int(a.data, 2) ^ int(b.data, 2), 1 << 9)
        for c in (0, 1):
            self.compare(ops, c, c == 0, reports=24)

    def test_aligned(self):
        # This single instruction inserts all eighteen possible idle digits.
        self.compare(["00+"], 1, False, reports=20)

    def test_large_input(self):
        self.compare(["P"]*4 + ["10+"]*8, 0, False, reports=40)

    def test_shape(self):
        for c, p in product((-1, 2), (0, 1)):
            with self.assertRaises(ValueError):
                install([], c, p)
            with self.assertRaises(ValueError):
                install([], p, c)
        with self.assertRaises(ValueError):
            install(["11?"])
        with self.assertRaises(ValueError):
            read(install([]), [], 0)
        with self.assertRaises(ValueError):
            station(contact([]), -1)
