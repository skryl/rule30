import os
import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_vote.hidden_tile_holly_vote import OPS, apply, initial, replay, tables
from research.general.orbits.orbits import EXE


class VoteTests(unittest.TestCase):
    def test_all_local_instructions_and_errors(self):
        for commands in product(OPS, repeat=3):
            code = "".join(commands)
            m = tables(code)[2]
            for bit in (0, 1):
                digits = [apply(code[:i], bit) for i in range(3)]
                raw = 4*digits[0]+2*digits[1]+digits[2]
                for error in (0, 1, 2, 4):
                    self.assertEqual(m >> (raw ^ error) & 1, apply(code, bit))

    def test_hold_is_majority(self):
        self.assertEqual(tables("HHH"), (0xE8,)*3)
        self.assertEqual(initial(1, [-2, 0]), "101")

    def test_bad_parameter(self):
        for args in ((0, "", []), (2, "H", []), (0, "Q", []), (0, "H", [-4]),
                     (0, "H", [1]), (1, "X", [0, 0])):
            with self.assertRaises(ValueError):
                replay(*args)


@unittest.skipUnless(os.getenv("VOTE_FULL") and EXE.is_file() and INVERSE_EXE.is_file(),
                     "set VOTE_FULL=1 and build the native runners")
class VoteReplayTests(unittest.TestCase):
    def test_live(self):
        r = replay(1, "XHHX01XHH", [0, 3, 6], right="110010010101")
        self.assertTrue(r.protected)
        self.assertEqual(r.output, "000101000")
        self.assertEqual(r.packets,
                         ("111", "111", "110", "100", "000", "000", "001", "011", "110", "100"))

    def test_limit(self):
        r = replay(1, "HHH", [0, 1])
        self.assertFalse(r.protected)
        self.assertEqual((r.output, r.expected), ("110", "111"))

    def test_seed(self):
        r = replay(0, "XHH", [-2, 1])
        self.assertTrue(r.protected)
        self.assertEqual(r.output, "111")
