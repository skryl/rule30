import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_use as uses


class GeneratedWriteTests(unittest.TestCase):
    def test_alternation(self):
        name, writes = uses.replay(0, 0, 0, 0, 4, backend="python")
        self.assertEqual((name, writes), ("python", [(1, 1, 0, 1), (3, 0, 0, 0)]))

    def test_choice(self):
        for x in (0, 1):
            _, writes = uses.replay(0, 1, x, 1, 2, "1001011", "python")
            self.assertEqual(writes, [(1, 0, 1-x, 1-x)])


if __name__ == "__main__":
    unittest.main()
