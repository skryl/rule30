from itertools import product
import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge as run


class MergeTests(unittest.TestCase):
    def test_literal_inputs(self):
        source = run.live.repeat.inverse(*run.live.waveform((8000, 32)))
        base = run.initial(source, (0, 0, 0, 0))
        for word in product(range(2), repeat=4):
            row = run.initial(source, word)
            self.assertEqual(tuple(row[j] for j in run.PINS), word)
            self.assertEqual(sum(a != b for a, b in zip(row.data, base.data)), sum(word))

    def test_gate_and_rewrite(self):
        source = run.live.repeat.inverse(*run.live.waveform((8000, 32)))
        for word in product(range(2), repeat=4):
            row = run.initial(source, word)
            u, s, v, q = run.table(*word)
            self.assertEqual(list(row.cone(run.WEST-1, run.WEST-1, 1))[-1], (u,))
            self.assertEqual(list(row.cone(run.H-3, run.H-3, 3))[-1], (s,))
            self.assertEqual(v, word[1] ^ (word[0] | s))
            self.assertEqual(q, int(not any(word)))


if __name__ == "__main__":
    unittest.main()
