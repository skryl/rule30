from itertools import product
import unittest

from research.general.nor_chain.nor_chain import replay


class ChainTests(unittest.TestCase):
    def test_truth_tables_and_both_changes(self):
        for gate in range(16):
            for x, y, fa, fb in product((0, 1), repeat=4):
                flips = [(0, part) for part, bit in (("a", fa), ("b", fb)) if bit]
                s, = replay([(gate, y)], x, flips=flips)
                a, b = x ^ fa, x ^ fa ^ fb
                self.assertEqual(tuple(s), (0, 0, x, 1 - x, a, 1 - a, b,
                                            (gate >> (2 * b + y)) & 1))

    def test_ordinary(self):
        stages = list(replay([], extra=21))
        for k, s in enumerate(stages):
            self.assertEqual((s.tick, s.site), (312 * k, -144 * k))
            self.assertEqual((s.selector, s.right, s.left, s.result),
                             (k % 2, 1 - k % 2, 1 - k % 2, 1 - k % 2))

    def test_last_sensitive_gate(self):
        ops = [(7, 1)] * 4 + [(7, 0)]
        base = list(replay(ops, extra=8))
        for part in ("a", "b"):
            edited = list(replay(ops, extra=8, flips=[(1, part)]))
            self.assertEqual([i for i, (s, t) in enumerate(zip(base, edited))
                              if s.selector != t.selector], [2, 3, 4])

    def test_interleaved(self):
        ops = [(k % 16, k % 2) for k in range(64)]
        changes = [(k, "a") for k in range(0, 64, 2)] + [(k, "b") for k in range(0, 64, 3)]
        x = 1
        for k, s in enumerate(replay(ops, x, flips=changes)):
            self.assertEqual(s.selector, x)
            g, arg = ops[k]
            x = (g >> (2 * (x ^ (k % 2 == 0) ^ (k % 3 == 0)) + arg)) & 1
            self.assertEqual(s.result, x)

    def test_invalid(self):
        for change in [(1, "b"), (-1, "a"), (0, "next")]:
            with self.assertRaises(ValueError):
                list(replay([], extra=1, flips=[change]))
