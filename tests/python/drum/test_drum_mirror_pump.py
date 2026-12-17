import unittest
from itertools import product

from research.drum.mirror_pump.drum_mirror_pump import MEMORY, commands, install, replay


class DrumMirrorPumpTests(unittest.TestCase):
    def test_all_branches(self):
        self.assertEqual(len(set(MEMORY)), 8)
        for bits in product("01", repeat=3):
            word = "".join(bits)
            for n in (0, 1, 3):
                with self.subTest(word=word, n=n):
                    _, sent, received, memory, checks, _ = replay(word, n)
                    self.assertEqual((sent, received), (word, word))
                    self.assertEqual(memory, MEMORY[int(word[::-1], 2)])
                    self.assertEqual(checks, 1+3*n)

    def test_tails(self):
        expected = replay("101", 1)
        actual = replay("101", 1, "python", "011", "1011")
        self.assertEqual(actual[1:], expected[1:])

    def test_strip(self):
        for n in (0, 2):
            self.assertEqual(len(commands(n)), 48+24*n)
            self.assertEqual(install(n).start, -919-456*n)

    def test_errors(self):
        with self.assertRaises(ValueError):
            replay("111", -1)
        with self.assertRaises(ValueError):
            replay("00", 0)
