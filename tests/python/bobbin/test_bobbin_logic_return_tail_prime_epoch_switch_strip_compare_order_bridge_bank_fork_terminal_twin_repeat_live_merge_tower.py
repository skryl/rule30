import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower as run


class GrowthTests(unittest.TestCase):
    def test_sweep(self):
        _, paths = run.replay(run.RANKS[:4], 4096, "python")
        self.assertEqual(len(paths), 16)
        for n in range(3):
            for path in paths:
                self.assertIn(path[n][0], (1, 3))
                self.assertLess(path[n][1], 1 << n)
            modes = {(path[n][2], path[n][3]) for path in paths}
            self.assertEqual(modes, {(0, 0), (0, 1), (1, 0), (1, 1)})

    def test_wrong_address_rejected(self):
        with self.assertRaises(AssertionError):
            run.replay((3, 9), 64, "python")


if __name__ == "__main__":
    unittest.main()
