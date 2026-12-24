"""A fixed four-bit readout for the accumulating counter at rank zero."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_chain as chain


def sample(words, k):
    word = words[chain.stage(k)]
    return tuple(word >> j & 1 for j in (7, 9, 13, 14))


class SwitchRegisterTest(TestCase):
    def test_uniform_code(self):
        # Calibration starts at signed visit 3. Controller 2 enables
        # the next increment. Learn one table for every initial load.
        baseline, = chain.trace([19], chain.stage(18))
        table = {}
        for j in range(16):
            x, y, z, w = sample(baseline, 3+j)
            self.assertEqual(x+2*y, (3+j) % 4)
            self.assertEqual(x ^ z, (j // 4) % 2)
            table[x, y, z, w] = j // 4
        self.assertEqual(len(table), 16)

        # Only the sampled prefix is needed for the comparison through
        # index 14. The unbounded theorem loads the full shifted word.
        cases = list(product(range(4), range(4)))
        loads = [baseline[16*(3+(state-3) % 4+4*n)] for state, n in cases]
        runs = chain.trace(loads, chain.stage(8))
        for (state, n), words in zip(cases, runs):
            for k in range(9):
                x, y, z, w = sample(words, k)
                self.assertEqual(x+2*y, state)
                self.assertEqual(x ^ z, n % 2)
                self.assertEqual(table[x, y, z, w], n % 4)
                n += state == 2
                state = (state+1) % 4
