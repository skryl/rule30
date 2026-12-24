"""The compared bit is the next instruction's physical input."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order as order
from research.general.orbits.orbits import sample


class StripCompareOrderTest(TestCase):
    def test_program_independent_of_input(self):
        cs = (order.compare(1, 2), order.write(2, 1, 1))
        x, y = (order.layout(cs, q) for q in (0, 1))
        self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
        self.assertEqual([j for j in range(x.start, 3) if x[j] != y[j]], [1])
        self.assertEqual((x.left, x.right), (order.WALL, "0"))

    def test_swapped_counts(self):
        for c, d, target in product((1, 2), (1, 2), (0, 1)):
            cache = []
            for a, b in ((1, 2), (2, 1)):
                cs = (order.compare(a, b), order.write(c, d, target))
                _, duration, values = order.replay(cs, 0)
                self.assertEqual(values, (int(a <= b), target ^ ((a <= b) and (d < c))))
                row = order.layout(cs, 0)
                tick = 16*(a+b+1)
                # The complete pending command row through ray 2 is identical.
                # Compare all sites in its finite patch and one extra period.
                n = len(row.data)+14
                _, (bits,) = sample(row, [(tick, 3-tick-n, n+2)])
                cache.append((duration, bits[:-2], bits[-2:]))
            self.assertEqual(cache[0][:2], cache[1][:2])
            self.assertEqual((cache[0][2], cache[1][2]), ("11", "01"))

    def test_all_settings_and_chain(self):
        cs = [order.Cell(a, b, p, z) for a, b in ((1, 1), (2, 1), (1, 2))
              for p, z in product((0, 1), repeat=2)]
        for q in (0, 1):
            _, duration, values = order.replay(cs, q, cycles=50)
            self.assertEqual(len(values), len(cs))
            self.assertEqual((2*len(order.complete(cs))+8*duration) % 14, 0)

    def test_scalar(self):
        for cs in ((), (order.compare(0, 0),), (order.write(1, 0, 1),)):
            self.assertEqual(order.replay(cs, 1)[1:], order.replay(cs, 1, backend="python")[1:])
            self.assertEqual(order.layout(cs, 1), order.layout(cs, 1, "python"))
