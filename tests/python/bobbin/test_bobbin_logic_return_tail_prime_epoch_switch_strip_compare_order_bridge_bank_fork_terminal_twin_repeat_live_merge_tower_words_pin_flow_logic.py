import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_logic as logic


class LogicFanout(unittest.TestCase):
    def test_both_polarities(self):
        _, start, period, groups = logic.replay(96, 256, backend="python")
        self.assertEqual((start, period), (129, 8))
        self.assertEqual(groups[0], (133, (5, 6), [41, 49, 62, 69]))
        self.assertEqual(groups[1], (129, (6, 5), [41, 49, 62, 69]))

    def test_controls_and_suffixes(self):
        self.assertEqual(logic.recurring("python"), ("python", 12))


if __name__ == "__main__":
    unittest.main()
