import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return_depth_trace_launch_input as choices


class InputDependentTests(unittest.TestCase):
    def test_pins(self):
        for k, d in enumerate((7, 8)):
            name, pair = choices.pair(k, d, backend="python")
            self.assertEqual(name, "python")
            self.assertEqual(min(v[2] for v in pair), d+1)
            self.assertNotEqual(pair[0][2], pair[1][2])

    def test_generated(self):
        name, rows = choices.generated(2, "python")
        self.assertEqual(name, "python")
        self.assertEqual(rows, [(8192, 1, 8, 4), (24576, 0, 10, 5)])


if __name__ == "__main__":
    unittest.main()
