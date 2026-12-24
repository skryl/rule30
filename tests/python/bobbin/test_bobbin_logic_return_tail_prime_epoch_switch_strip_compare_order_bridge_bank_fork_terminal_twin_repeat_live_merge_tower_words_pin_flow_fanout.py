import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words_pin_flow_fanout as fan


class SimultaneousWrites(unittest.TestCase):
    def test_recurring_six(self):
        _, s, p, t, pair, old, mask, sites = fan.replay(
            width=128, ticks=256, backend="python")
        self.assertEqual((s, p, t), (176, 8, 177))
        self.assertEqual((pair, old, mask), ((7, 6), 1, 0))
        self.assertEqual(sites, [27, 31, 60, 73, 88, 94])

    def test_recurring_forty_four(self):
        _, s, p, t, pair, old, mask, sites = fan.replay(
            width=2048, ticks=2720, backend="python")
        self.assertEqual((s, p, t), (2693, 16, 2706))
        self.assertEqual((pair, old, mask), ((4, 7), 1, 1))
        self.assertEqual((sites[0], sites[-1], len(sites)), (82, 1954, 44))
        self.assertTrue(all(j-i >= 4 for i, j in zip(sites, sites[1:])))


if __name__ == "__main__":
    unittest.main()
