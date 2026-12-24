import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace as trace


class DecisionWordTests(unittest.TestCase):
    def test_single_orbit(self):
        name, depths, rows = trace.replay(0, 0, 2, 12, "python")
        self.assertEqual((name, depths), ("python", [7, 8, 10]))
        self.assertEqual(rows[0], rows[-1])
        for col in (0, 1):
            self.assertEqual({row[col] for row in rows}, set(range(4)))

    def test_other_alignment(self):
        _, depths, _ = trace.replay(1, 1, 2, 12, "python")
        self.assertEqual(depths, [4, 6, 8])


if __name__ == "__main__":
    unittest.main()
