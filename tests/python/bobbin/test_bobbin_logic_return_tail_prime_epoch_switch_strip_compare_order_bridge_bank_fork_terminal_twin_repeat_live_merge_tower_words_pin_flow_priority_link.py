import unittest
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link as link


class PriorityLinkTests(unittest.TestCase):
    def test_four_writes(self):
        for gap in (1, 2, 3, 4, 5, 6, 13):
            for z, a, b, c in product((0, 1), repeat=4):
                op = {1: not (a or b), 2: a and b}.get(gap, b)
                expected = [(1, 1-z), (5, int(z == a)), (9, int(a == b)), (4*gap+9, c^op)]
                for prior in ((), (1, 0, None)):
                    name, actual = link.read(
                        z, a, b, c, gap, prior, (0, 1, None), 1, "10011", "python"
                    )
                    self.assertEqual((name, actual), ("python", expected))

    def test_adjacent_computed_operand(self):
        for a, b, c in product((0, 1), repeat=3):
            _, writes = link.read(0, a, b, c, 1, backend="python")
            self.assertEqual(writes[-1][1], (a == b == 0) ^ c)


if __name__ == "__main__":
    unittest.main()
