from itertools import product
from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_channel import (
    middle, program, shortest, signature, trace,
)


class ChannelTest(TestCase):
    def test_all_signatures(self):
        words = shortest()
        self.assertEqual(len(words), 5**6)
        self.assertEqual(max(map(len, words.values())), 16)
        for sig, w in words.items():
            self.assertEqual(signature(w), sig)
            w2 = program(sig[0], sig[1:])
            self.assertEqual(signature(w2), sig)
            self.assertLessEqual(len(w2), 29)
            self.assertLessEqual(len(w), len(w2))

    def test_actual_source(self):
        # All 3125 functions with arbitrary fixed left and right operands.
        l, r = '34123', '114430'
        for g in product(range(5), repeat=5):
            d = sum(g) % 5
            w = middle(l, r, d, g)
            for p in range(5):
                self.assertEqual(trace(l+w+r, p), (p, (p+d) % 5, g[p]))

    def test_direct_and_shortest(self):
        for direct in (False, True):
            for d in range(5):
                g = (1, 3, 0, 1, 4)
                w = middle('', '', d, g, direct=direct)
                for p in range(5):
                    self.assertEqual(trace(w, p), (p, (p+d) % 5, g[p]))

    def test_invalid(self):
        for args in (('5', '', 0, range(5)), ('', '', 5, range(5)),
                     ('', '', 0, range(4)), ('', '', 0, (0, 0, 0, 1, 5))):
            with self.assertRaises(ValueError):
                middle(*args)
