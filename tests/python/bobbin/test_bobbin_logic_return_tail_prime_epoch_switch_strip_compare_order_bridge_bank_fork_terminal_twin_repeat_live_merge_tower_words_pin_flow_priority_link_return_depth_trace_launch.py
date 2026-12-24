import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch as launch


class TriggeredReadTests(unittest.TestCase):
    def test_first_launch(self):
        name, rows = launch.replay(1, 8, "python")
        self.assertEqual((name, rows), ("python", [(8192, 4, 7, 1, 0, 1, 1, 1, 0)]))

    def test_other_receiver(self):
        _, rows = launch.replay(2, 8, "python")
        self.assertEqual(rows[1][:3], (16384, 4, 8))


if __name__ == "__main__":
    unittest.main()
