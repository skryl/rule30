import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input_wait as waits


class WaitTests(unittest.TestCase):
    def test_rotate(self):
        name, results = waits.check(4, 4, [0, 1, 3], "python")
        self.assertEqual(name, "python")
        self.assertEqual([silent for _, silent in results], [[0, 4], [3, 7], [1, 5]])

    def test_lower(self):
        self.assertEqual(waits.intervene(2, 10, "python"), [3, 3])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            waits.windows("010x", 2, 3, "python")


if __name__ == "__main__":
    unittest.main()
