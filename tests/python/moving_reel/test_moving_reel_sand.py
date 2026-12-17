import unittest

from research.moving_reel.sand.moving_reel_sand import DEVICE, code, padding, replay, source, tape
from research.general.orbits.orbits import EXE, cone
from research.general.rule30.rule30 import words


class SandTests(unittest.TestCase):
    def test_sparse(self):
        self.assertEqual(tuple(map(len, DEVICE.program.rules)), (12, 12, 8, 8, 12, 68, 0, 0))
        for bits in words(4):
            left, right = padding(bits)
            self.assertEqual(left+right, 9*4**len(bits))
            for active in (0, 1):
                word = tape(bits, active)
                self.assertEqual(word.count("1"), 3)
                self.assertEqual(int(word[left+2]), active)

    def test_literal(self):
        for bits in words(2):
            k = source(bits, literal=True)
            self.assertEqual(replay(bits, "python")[1], None if k is None else 143*k+20)

    def test_residual(self):
        for bits in ("00001", "10000", "00011", "10100", "11010"):
            k = source(bits)
            self.assertEqual(replay(bits)[1], None if k is None else 143*k+20)

    def test_addresses(self):
        for w in words(2):
            a, b = code(w+"011"), code(w+"101")
            j = 5-143*len(w)
            self.assertNotEqual(a[j], b[j])
            self.assertEqual(cone(a, j+1, 400), cone(b, j+1, 400))
            self.assertEqual(a[j], code(w)[j])

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_long(self):
        bits = "0"*13+"1"+"0"*25
        self.assertEqual(replay(bits, complete=False)[1], None)
        self.assertEqual(replay(bits+"11011", complete=False)[1], 143*len(bits)+20)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            tape("2", 1)
