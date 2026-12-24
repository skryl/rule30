import unittest
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_priority_link_return as feedback


class PriorityLinkReturnTests(unittest.TestCase):
    def test_live_record(self):
        for a, b, c in product((0, 1), repeat=3):
            _, states = feedback.replay(a, b, c, 1, 0, 1, 1, "110110", "python")
            self.assertEqual(states[0], f"{c}101")
            self.assertEqual(int(states[1][0]), c ^ (1-(a|b)))

    def test_subsequent_write(self):
        for c, d in product((0, 1), repeat=2):
            _, states = feedback.replay(0, 0, c, d, 0, 0, 2, backend="python")
            self.assertEqual(int(states[2][-1]), (c & d) ^ ((1-c) & (1-d)))


if __name__ == "__main__":
    unittest.main()
