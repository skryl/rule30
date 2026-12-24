import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth as depth


class GeneratedRecordTests(unittest.TestCase):
    def test_odd_depth(self):
        result = depth.replay(0, 0, 0, 4, 12, "python")
        self.assertEqual(result, ("python", (7, 4, [1, 0])))

    def test_even_depth(self):
        result = depth.replay(1, 1, 0, 3, 12, "python")
        self.assertEqual(result, ("python", (4, 2, [1, 1])))


if __name__ == "__main__":
    unittest.main()
