"""Independent short cones and unary operations for the two NOR gates."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin as twin
from research.general.rule30.rule30 import Row


class StripCompareOrderBridgeBankForkTerminalTwinTest(TestCase):
    def test_local_gates(self):
        for pins in product(range(2), repeat=4):
            a, b, c, d = pins
            u, s, _, q, j = twin.table(*pins)
            left = Row(f"1{b}{a}")
            right = Row(f"011{d}{c}00")
            self.assertEqual(list(left.cone(1, 1, 1))[-1], (u,))
            self.assertEqual(list(right.cone(3, 3, 3))[-1], (s,))
            self.assertEqual(q, 1-int(any(pins)))
            self.assertEqual(j, 87867 if any(pins) else 229338)

    def test_all_four_writes(self):
        modes = set()
        for a, b in product(range(2), repeat=2):
            modes.add(tuple(twin.table(a, b, 1-s, 0)[2] for s in range(2)))
        self.assertEqual(modes, set(product(range(2), repeat=2)))
