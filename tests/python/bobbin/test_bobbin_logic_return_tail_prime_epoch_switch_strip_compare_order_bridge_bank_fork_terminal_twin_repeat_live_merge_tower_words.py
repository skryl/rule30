import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower_words as run


class RankTests(unittest.TestCase):
    def test_all_higher_words(self):
        _, tables, pairs = run.replay(run.tower.RANKS[:4], 4096, "python")
        expected = {(n, j, high) for n in range(4) for j in range(n) for high in range(1 << (4-n))}
        self.assertEqual({p[:3] for p in pairs}, expected)
        self.assertEqual(len(pairs), len(expected))
        for n, table in enumerate(tables):
            self.assertEqual(len(table), 1 << n)
            self.assertEqual(sum(table) % 2, 1)

    def test_other_phase(self):
        first = run.replay(run.tower.RANKS[:3], 144, "python")
        second = run.replay(run.tower.RANKS[:3], 157, "python")
        self.assertEqual(first[1], second[1])


if __name__ == "__main__":
    unittest.main()
