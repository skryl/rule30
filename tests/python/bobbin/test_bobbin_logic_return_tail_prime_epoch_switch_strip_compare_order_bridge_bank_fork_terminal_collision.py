"""Check all local command truth tables for the collision."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_collision as collision


class StripCompareOrderBridgeBankForkTerminalCollisionTest(TestCase):
    def test_rule_and_choice(self):
        for pins in product(range(2), repeat=6):
            a, b, c, d, e, f = pins
            rows = collision.states(*pins)
            for row, following in zip(rows, rows[1:]):
                left, guard, old = row
                self.assertEqual(left ^ (guard | old), following[-1])
            self.assertEqual(rows[2][-1], a if b else c & d)
            self.assertEqual(rows[3][-1], (f ^ b) ^ (e | rows[2][-1]))

    def test_four_actions(self):
        for b in range(2):
            tables = set()
            for e, f in product(range(2), repeat=2):
                choices = [collision.states(s, b, s, s, e, f) for s in range(2)]
                tables.add(tuple(x[-1][0] for x in choices))
            self.assertEqual(tables, set(product(range(2), repeat=2)))
