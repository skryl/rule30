import unittest
from itertools import product

from research.moving_reel.march_logic.moving_reel_march_logic import OPS, install, replay
from research.moving_reel.march.moving_reel_march import install as copy


class MarchLogicTest(unittest.TestCase):
    def test_pairs(self):
        for c, d in product(OPS, repeat=2):
            for b in (0, 1):
                replay(c+d, b)
        self.assertEqual(replay("", 1, full=True).history, "1")

    def test_program(self):
        w = "NIN1IN0I"
        self.assertEqual(replay(w, full=True).history, "011011000")
        self.assertEqual(replay(w, edit=0).history, "000111000")
        self.assertEqual(replay(w, edit=3).history, "011011000")

    def test_xor(self):
        self.assertEqual(replay("NINN", 1).history, "10010")
        self.assertEqual(replay("NINN", 1, edit=2).history, "10001")

    def test_same_seed(self):
        self.assertEqual(install("I", 1, 100, loop=True).data, copy(1, 100).data)
        a = install("N1IN", 0, 4, full=True)
        b = install("N1IN", 1, 4, full=True)
        self.assertEqual([j for j in range(a.start, 7) if a[j] != b[j]], [3])

    def test_continuous(self):
        self.assertEqual(replay("N", turns=512).history, "01"*256+"0")
        self.assertEqual(replay("NIN1IN0I", turns=256).history, "0"+"11011000"*32)
