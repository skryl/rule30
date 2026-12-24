import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow as flow


class FreshWrites(unittest.TestCase):
    def test_swap(self):
        self.assertEqual(flow.local(), 12)

    def test_every_band(self):
        _, longest = flow.replay(width=36, ticks=256, backend="python")
        self.assertLess(longest, 6*(31+2+6))
        _, x, y = flow.histories(8, 2, 64, 36, 256, "python")
        masks = list(flow.events(x, y))
        self.assertGreater(sum(v >> 3 & 1 for v in masks), 30)
        self.assertEqual(masks[0] & 7, 6)
        self.assertFalse(any(v & 7 for v in masks[4:]))


if __name__ == "__main__":
    unittest.main()
