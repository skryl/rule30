"""Repeated physical handoffs and recurring initial stock."""

import unittest
from itertools import product

from research.bobbin.relay.bobbin_relay_rec import (
    JOINT, MASKS, compile_prefix, direct, miniature, trace,
)
from research.bobbin.relay.bobbin_relay_shadow import move, previous
from research.general.orbits.orbits import EXE


class Recursive(unittest.TestCase):
    def test_joint(self):
        for q, r, override in product(range(2), range(3), range(2)):
            first, out = previous(JOINT, 17, 2*q)
            self.assertEqual(out, 0)
            self.assertEqual(first >> 9 & 1, q)
            second = (first & ~(1 << 9)) | (override << 9)
            self.assertEqual(previous(second, 17, r)[1], 2*override)

    def test_nested(self):
        blocks = [[], [("NAND", 1)], [("AND", 1), ("XOR", 1)], [("OR", 0)]]
        x, width = compile_prefix(blocks)
        y, size = compile_prefix(blocks[1:])
        self.assertEqual(width, size+17)
        self.assertEqual(x, JOINT | ((move(y, 1) & ((1 << size)-1)) << 17))
        for a, b, flip in product(range(2), range(2), (None, -1, 0, 1, 2)):
            trace(a, b, blocks, flip=flip)
        for op, arg in product(MASKS, range(2)):
            for change in (None, -1, 0, 1, 3):
                trace(arg, 1, [[(op, arg)]]*6, flip=change)

    def test_persistent(self):
        blocks = [[("XOR", 1)]]*64
        self.assertEqual(trace(1, 1, blocks), "01"*32)
        self.assertEqual(trace(1, 1, blocks, flip=-1), "10"*32)
        self.assertEqual(trace(1, 1, blocks, flip=1), "01"+"10"*31)

    def test_periodic_supply(self):
        row = miniature(0)
        raw = sum(row[-1-i] << i for i in range(1200))
        self.assertEqual(raw & 511, 0x19e)
        self.assertEqual(raw >> 9, move(raw, 1) & ((1 << 1191)-1))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_real(self):
        for bit, changed in product(range(2), (None, 0, 1, 2)):
            _, raw = direct(bit, changed)
            self.assertEqual(int(raw[0]), 1-bit)
            for i in range(3):
                self.assertEqual(raw[i] == raw[i+1], changed == i)


if __name__ == "__main__":
    unittest.main()
