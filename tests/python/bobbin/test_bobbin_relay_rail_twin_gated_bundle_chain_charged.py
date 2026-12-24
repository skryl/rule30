"""Independent charged detector and contact tests on arithmetic pulse trains."""

from itertools import product
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged import (
    View, bank, expected, install, observe, tap,
)


class TestCharged(TestCase):
    def test_all_phases(self):
        for d, a, b, q in product((1, 2, 3, 7), (0, 1, 2, 6), (0, 1, 5), (0, 1, 9)):
            lines = ((a, b),)*d
            g = max(bank(lines))+1
            for r in range(d):
                cells, target = expected(g, lines, d*q+r)
                source = observe(g, d, cells.pop)
                self.assertEqual(source, target)
                self.assertFalse(cells)
                self.assertEqual(source.low.time-source.start.time, 15*d*(a*q+b))
                self.assertEqual(source.start.rays, source.low.rays)

    def test_stop_continuation(self):
        for d in (1, 2, 3, 8):
            lines = (None,)*d
            g = max(bank(lines))+1
            for i in range(2*d+1):
                cells, target = expected(g, lines, i)
                result = observe(g, d, cells.pop)
                self.assertEqual(result, target)
                self.assertEqual(result.opcode, 1)
                self.assertEqual(result.low.time-result.start.time, 15*d*i)

    def test_paired_payment(self):
        x = ((0, 0), None)
        y = ((0, 1), None)
        self.assertEqual(bank(x), (1, 1, 0, 2))
        self.assertEqual(bank(y), (1, 3, 0, 2))
        self.assertEqual(install(4, x, 0).data, install(4, y, 0).data)
        copied = []
        for b, lines in enumerate((x, y)):
            cells, target = expected(4, lines, 0)
            self.assertEqual(target.start, View(187410, 275048))
            self.assertEqual(tap(target.start), (187410, -87230, 1))
            self.assertEqual(cells[tap(target.start)], b)
            copied.append(observe(4, 2, cells.pop))
        self.assertEqual(copied[0][:-1], copied[1][:-1])
        self.assertNotEqual(copied[0].low, copied[1].low)

    def test_offset(self):
        origin = View(531, 854)
        lines = ((1, 0), None)
        cells, target = expected(4, lines, 23, origin)
        self.assertEqual(observe(4, 2, cells.pop, origin), target)

    def test_errors(self):
        with self.assertRaises(ValueError):
            install(3, ((0, 1), None), 0)
        with self.assertRaises(ValueError):
            bank(())
        with self.assertRaises(ValueError):
            bank(((-1, 2),))
        with self.assertRaises(ValueError):
            observe(2, 3, None)


if __name__ == "__main__":
    main()
