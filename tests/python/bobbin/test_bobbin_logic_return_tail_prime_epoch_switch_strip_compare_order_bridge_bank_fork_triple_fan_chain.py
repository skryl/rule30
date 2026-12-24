"""Replay and extend a physical clear/invert command without touching the run."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_triple_fan_chain as chain


class StripCompareOrderBridgeBankForkTripleFanChainTest(TestCase):
    def test_first_link(self):
        stage = chain.plan(0, backend="python")
        self.assertEqual(stage, chain.Stage(0, 3215, 3216, 3216, 3400))
        self.assertEqual(chain.sensitive(0, stage.arrive, backend="python"), (0,))
        states = ((1, 0, 1, 0), (0, 0, 0, 0), (0, 0, 0, 0), (1, 1, 0, 0))
        for w in range(8):
            self.assertEqual(chain.run(stage, w, backend="python")[1], states[w % 4])
            self.assertEqual(chain.run(stage, w)[1], states[w % 4])

    def test_first_instruction(self):
        stage = chain.plan(0)
        for bit, mode in product(range(2), repeat=2):
            w = chain.compile_word(bit, [mode], [stage])
            self.assertEqual(w & 1, bit)
            self.assertLess(w, 4)
            self.assertEqual(chain.run(stage, w)[1][0], mode)
            self.assertEqual(chain.run(stage, w+4)[1], chain.run(stage, w)[1])

    def test_inputs(self):
        with self.assertRaises(ValueError):
            chain.deck(-1)
        with self.assertRaises(ValueError):
            chain.compile_word(2, [], [])
        with self.assertRaises(ValueError):
            chain.compile_word(0, [0], [])
        with self.assertRaises(ValueError):
            chain.compile_word(0, [2], [chain.plan(0)])
