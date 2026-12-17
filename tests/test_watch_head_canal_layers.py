from unittest import TestCase

from research.general.rule30.rule30 import words
from research.watch_head_canal.layers.watch_head_canal_layers import check, inspect, stack, stride
from research.watch_head_canal.parity.watch_head_canal_parity import parity, tape


class CanalLayers(TestCase):
    def test_deep(self):
        for depth in range(4):
            for word in words(4):
                x = stack(depth, word)
                self.assertEqual(stride(len(x)), 4**depth)
                self.assertEqual(x[4**depth-1::4**depth], tape(word))
                slot, writes, first = check(depth, word, 3)
                self.assertEqual(slot, inspect(x, 3))
                self.assertGreaterEqual(writes, depth*len(tape(word))+3*len(word)+2)
                self.assertEqual(first is None, not word.count("1") % 2)
                if not depth:
                    self.assertEqual((slot, writes, first), parity(word, 3))

    def test_positions(self):
        for word in ("1", "0", "110101"):
            for depth in range(3):
                slot, _, first = check(depth, word)
                moved, _, second = check(depth, word, 17)
                self.assertEqual(moved.strobe, slot.strobe)
                self.assertEqual(moved.base, slot.base+41*17)
                self.assertEqual(second, first+129*17 if first else None)

    def test_domain(self):
        with self.assertRaises(ValueError):
            stack(-1, "1")
        with self.assertRaises(ValueError):
            stride(-1)
        with self.assertRaises(ValueError):
            inspect("2")
