import unittest
from itertools import product

from research.general.nor_dual.nor_dual import replay


class DualTests(unittest.TestCase):
    def test_every_raw_combination(self):
        for x, f, g, y, z in product(range(2), repeat=5):
            edits = [(0, leg) for leg, bit in zip("abyz", (f, g, y, z)) if bit]
            s, = replay([], x, extra=1, flips=edits)
            b = x ^ f ^ g
            self.assertEqual((s.a, s.b, s.y, s.z), (x ^ f, b, y, z))
            self.assertEqual((s.right, s.left), (y ^ (1 - b), z ^ b))
            self.assertEqual((s.right != y) + (s.left != z), 1)
            self.assertEqual(s.carry, b & (1 - z))
            self.assertEqual(s.result, 1 - s.carry)

    def test_unedited(self):
        for k, s in enumerate(replay([], extra=18)):
            self.assertEqual((s.tick, s.site), (624 * k, -288 * k))
            self.assertEqual((s.y, s.z), (0, 0))
            self.assertEqual((s.right, s.left), (1 - k % 2, k % 2))

    def test_destination_exchange(self):
        base = list(replay([], extra=24))
        for leg in "abz":
            changed = list(replay([], extra=24, flips=[(1, leg)]))
            for k in range(2, 24):
                self.assertEqual((base[k].right, base[k].left),
                                 (changed[k].left, changed[k].right))

    def test_repeated_changes(self):
        ops = [(i % 16, (i // 16) % 2) for i in range(48)]
        edits = [(i, leg) for i in range(len(ops)) for bit, leg in enumerate("abyz")
                 if i & (1 << bit)]
        x = 1
        for k, stage in enumerate(replay(ops, x, flips=edits)):
            self.assertEqual(stage.incoming, x)
            self.assertEqual(stage.b, x ^ (k & 1) ^ (k >> 1 & 1))
            self.assertEqual((stage.y, stage.z), (k >> 2 & 1, k >> 3 & 1))
            gate, arg = ops[k]
            x = (gate >> (2 * stage.carry + arg)) & 1
            self.assertEqual(x, stage.result)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            list(replay([], extra=1, flips=[(0, "z1")]))
