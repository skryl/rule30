import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_use_range as gates


class GeneratedBranchTests(unittest.TestCase):
    def test_complete(self):
        for a, b, d in ((0, 0, 7), (1, 1, 4)):
            self.assertEqual(gates.complete(a, b, 0, d, 1, "101", "python"), ("python", [8]))

    def test_original(self):
        _, rows = gates.visit(0, 0, 0, 7, (0, 0, 0), 2, backend="python")
        self.assertEqual([r[:2] for r in rows], [(1, 1), (0, 0)])


if __name__ == "__main__":
    unittest.main()
