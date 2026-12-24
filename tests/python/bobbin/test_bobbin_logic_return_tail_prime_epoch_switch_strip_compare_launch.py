"""One live comparison and two independent distant data pins."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_launch as launch


class StripCompareLaunchTest(TestCase):
    def test_only_three_pins(self):
        base = launch.layout(0, 0, 0, 0)
        for n in (0, 1, 3, 8):
            for pins, at in (((1, 0, 0), 0), ((0, 1, 0), -182-24*n), ((0, 0, 1), -183-24*n)):
                row = launch.layout(n, *pins)
                self.assertEqual(row.left, base.left)
                self.assertEqual([i for i in range(row.start-72, 48) if row[i] != base[i]], [at])

    def test_gate_and_path(self):
        for n in (0, 1, 15, 45):
            for s, d, b in product((0, 1), repeat=3):
                _, tick, at, count, value = launch.replay(n, s, d, b)
                self.assertEqual((tick, at), (108+12*n, -75-12*n))
                self.assertEqual(count, (tick-1)//256)
                self.assertEqual(value, b ^ (d | s))

    def test_long_flight(self):
        for s in (0, 1):
            _, tick, at, count, value = launch.replay(256, s, 0, 1)
            self.assertEqual((tick, at, count), (3180, -3147, 12))
            self.assertEqual(value, 1-s)
