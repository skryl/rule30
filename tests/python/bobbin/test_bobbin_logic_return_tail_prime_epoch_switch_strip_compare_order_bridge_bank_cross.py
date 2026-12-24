"""Load all eight triples and route either low bit to the third register."""

from itertools import product
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_cross as cross
from research.general.orbits.orbits import EXE


class StripCompareOrderBridgeBankCrossTest(TestCase):
    def test_each_temporal_word(self):
        words = cross.board()
        self.assertEqual((len(words), words[117:119], words[-2:]),
                         (214124, (0, 0x946B), (0x0F61, 0)))
        for j in range(119, len(words)):
            self.assertNotEqual(words[j-1], 0)
            next_tick = words[j-2] ^ (words[j-1] | words[j])
            self.assertEqual(words[j], ((next_tick << 1) & 65535) | (next_tick >> 15))

    def test_single_high_pin(self):
        for a, b in product(range(2), repeat=2):
            x, u = cross.literal(a, b, 0)
            y, v = cross.literal(a, b, 1)
            self.assertEqual((u, v, x[u], y[v]), (214084, 214084, 0, 1))
            self.assertEqual((x.left, x.start, x.right), (cross.bank.WEST, 1-28*105, "0"))
            self.assertEqual(x.data[:u-x.start], y.data[:u-x.start])
            self.assertEqual(x.data[u-x.start+1:], y.data[u-x.start+1:])

    @skipUnless(EXE.is_file(), "build orbit_fast to replay the long transfers")
    def test_eight_assignments(self):
        seen = {(i, v): set() for i, v in product(range(2), repeat=2)}
        for a, b, e in cross.INPUTS:
            _, states, flights = cross.verify(a, b, e)
            self.assertEqual(states[0], (a, b, e))
            self.assertEqual(states[1], (1-a, b ^ (1-a), e ^ (1-(a & b))))
            self.assertEqual(set(states[:8]), set(cross.INPUTS))
            self.assertEqual(states[-1], states[0])
            for i, fixed in enumerate((b, a)):
                sent, old, new = flights[i]
                seen[i, fixed].add((sent, old))
                self.assertEqual(new, old ^ sent ^ cross.schedule(i, fixed).mask)
        for pairs in seen.values():
            self.assertEqual(pairs, set(product(range(2), repeat=2)))
