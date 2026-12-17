import itertools
import unittest

from research.two_six.overview import two_six as six
from research.two_six.tile import two_six_tile as tile


class TileTest(unittest.TestCase):
    def test_every_neighborhood(self):
        for digits in itertools.product(range(6), repeat=3):
            for mode in tile.TAPS:
                self.assertEqual(tile.operate(mode, digits), six.sweep(mode, digits))

    def test_input_rails(self):
        digits = tuple(range(6))
        for layout in tile.LAYOUT.values():
            r = tile.install(layout, digits)
            for k, d in enumerate(digits):
                self.assertEqual(r.read(tile.INPUT, k), d)
                self.assertEqual((r.bits >> (-15*k-r.start)) & (32767-517), layout)

    def test_two_zero_flags(self):
        for x, y in itertools.product(range(12), repeat=2):
            _, digits = six.initial(six.EXAMPLE, six.State(0, x, y))
            self.assertEqual(tile.flags(digits), (x != 0, y != 0))

    def test_large_and_empty_inputs(self):
        for digits in [(), (0,), (5,)*201, tuple(range(6))*55]:
            for mode in tile.TAPS:
                self.assertEqual(tile.operate(mode, digits), six.sweep(mode, digits))

    def test_scalar(self):
        for layout in tile.LAYOUT.values():
            row = tile.install(layout, (1, 4, 3, 5, 2))
            plain = {j: row.at(j) for j in range(row.start, row.stop)}
            for t in range(1, 8):
                plain = {j: plain[j-1] ^ (plain[j] | plain[j+1])
                         for j in range(row.start+t, row.stop-t)}
                packed = row.run(t)
                self.assertEqual(plain, {j: packed.at(j) for j in range(packed.start, packed.stop)})

    def test_three_lanes(self):
        for digits in itertools.product(range(6), repeat=3):
            p = tile.panel(digits)
            self.assertEqual(p.stop-p.start, 45*(len(digits)+4))
            last = p.run(7)
            for mode in tile.TAPS:
                self.assertEqual(tile.collect(last, len(digits), mode), six.sweep(mode, digits))

    def test_instruction_with_reinstallation(self):
        grow = (("incX", 1), ("incY", 0))
        for table in [six.EXAMPLE, grow, (("decY", 1, 0), ("decX", 0, 1))]:
            for x, y in itertools.product(range(5), repeat=2):
                a = six.initial(table, six.State(0, x, y))
                for _ in range(15):
                    self.assertEqual(tile.cycle(table, a), six.step(table, a))
                    a = six.step(table, a)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            tile.operate("twice", (6,))
        with self.assertRaises(IndexError):
            tile.install(tile.KEEP, ()).run(7).at(23)
