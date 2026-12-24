"""Parity, a raw NOR toggle, and a nonadjacent OR toggle in one execution."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_chain as chain


def bit(word, index):
    return word >> index & 1


class SwitchDecisionTest(TestCase):
    @classmethod
    def setUpClass(cls):
        # Visit 3 begins the aligned count at zero. Follow the same
        # starting patch through 16 successive counts and one more carry.
        cls.words, = chain.trace([19], chain.stage(3+4*17), width=22)

    def after(self, count, extra=0):
        return self.words[chain.stage(3+4*count+extra)]

    def test_parity(self):
        seen = set()
        for n in range(1, 17):
            word = self.after(n)
            self.assertEqual((bit(word, 7), bit(word, 9)), (1, 1))
            parity_cell = bit(word, 13)
            self.assertEqual(parity_cell, 1 ^ (n & 1))
            self.assertEqual(bit(self.after(n, 2) ^ word, 14), parity_cell)
            seen.add((n & 1, bit(word, 14), n >> 2 & 3))
        self.assertEqual(seen, set(product(range(2), range(2), range(4))))

    def test_nor(self):
        seen = set()
        for n in range(1, 17):
            word = self.after(n)
            x, y = bit(n, 0), bit(n, 1)
            self.assertEqual(bit(self.after(n+1) ^ word, 18), 1 ^ (x | y))
            seen.add((x, y, bit(word, 18), bit(n, 3)))
        self.assertEqual(seen, set(product(range(2), repeat=4)))

    def test_nonadjacent_or(self):
        seen = set()
        for n in range(1, 17):
            if bit(n, 1):
                word = self.after(n)
                x, y = bit(n, 0), bit(n, 2)
                self.assertEqual(bit(self.after(n+1) ^ word, 21), x | y)
                seen.add((x, y, bit(word, 21)))
        self.assertEqual(seen, set(product(range(2), repeat=3)))
