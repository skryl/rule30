from itertools import product
import unittest

from research.general.nand_pair.nand_pair import PACKETS, replay


class PairTests(unittest.TestCase):
    def test_independent_input_regions(self):
        masks = [{i for i, (a, b) in enumerate(zip(PACKETS[0], p)) if a != b}
                 for p in PACKETS]
        self.assertEqual([len(p) for p in PACKETS], [466] * 4)
        self.assertEqual(masks[3], masks[1] | masks[2])
        self.assertEqual((min(masks[1]), max(masks[1]), len(masks[1])), (262, 365, 60))
        self.assertEqual((min(masks[2]), max(masks[2]), len(masks[2])), (22, 215, 60))

    def test_every_preload_and_answer(self):
        for x, a, b, y, z in product(range(2), repeat=5):
            flips = [(0, leg) for leg, c in [("a", x ^ a), ("b", a ^ b)] if c]
            s, = replay([f"{y}{z}"], x, flips=flips)
            self.assertEqual(tuple(s), (0, 0, x, a, b, y, z, y ^ (1 - b), z ^ b,
                                        1 - (b & y)))

    def test_two_pairs(self):
        for x, first, second in product(range(2), range(4), range(4)):
            a, b = replay([f"{first:02b}", f"{second:02b}"], x)
            self.assertEqual(a.result, b.incoming)
            self.assertEqual((b.tick, b.site), (312, -154))

    def test_long_sequence_and_alternation(self):
        pairs = ["01", "11", "10", "00"] * 14
        stages = list(replay(pairs, extra=14, flips=[(i, "a") for i in range(4, 54, 5)]))
        self.assertEqual(len(stages), 70)
        for s, t in zip(stages, stages[1:]):
            self.assertEqual(s.result, t.incoming)
            self.assertEqual((s.left != s.y) + (s.right != s.z), 1)
        for s in stages[56:]:
            self.assertEqual((s.y, s.z, s.result), (1, 0, 1 - s.incoming))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            list(replay(["101"]))
        with self.assertRaises(ValueError):
            list(replay(["11"], flips=[(1, "a")]))
