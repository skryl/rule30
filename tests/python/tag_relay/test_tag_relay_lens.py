import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE as FAST_EXE
from research.tag_relay.lens.tag_relay_lens import evaluate, replay, turn


class TestLens(unittest.TestCase):
    def test_all(self):
        for mask in range(256):
            self.assertEqual(len(turn(mask)), 799)
            for i in range(8):
                self.assertEqual(evaluate(mask, i), mask >> i & 1)

    def test_other_east(self):
        for weight in range(9):
            mask = (1 << weight) - 1
            for i in range(8):
                self.assertEqual(evaluate(mask, i, -1), int(i < weight))

    @unittest.skipUnless(FAST_EXE.is_file() and INVERSE_EXE.is_file(), "build fast kernels")
    def test_full(self):
        ms = (0x40, 0x03, 0x93, 0xfe)
        for i in (0, 6):
            self.assertEqual(replay(ms, i), "".join(str(m >> i & 1) for m in ms))
