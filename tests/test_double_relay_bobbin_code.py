"""Check the code law against raw cyclic tag commands."""
import itertools
import unittest

from research.double_relay.bobbin_code.double_relay_bobbin_code import Compiler, SOURCE, TEN, marks, replay, rotating
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan


class Code(unittest.TestCase):
    def test_identity(self):
        identity = rotating(SOURCE, ((0,),))
        for n in range(6):
            for bits in itertools.product("01", repeat=n):
                w = "".join(bits)
                self.assertEqual(identity.state(0, w), scan(0, w))
                self.assertEqual(TEN.state(0, "".join(b+"0" for b in w)), scan(0, w))

    def test_commands(self):
        for n in (0, 2, 4, 6):
            for bits in itertools.product("01", repeat=n):
                w = "".join(bits)
                self.assertLessEqual(5*len(TEN.compile(w))+1, 50*n+21)
                self.assertEqual(list(replay(w, 80))[0][2], w)

    def test_merge_and_split(self):
        trace = list(replay(marks(14, 8), 60))
        self.assertEqual(trace[8][2][0], "1")
        self.assertEqual(trace[15][2][0], "1")
        self.assertEqual(trace[15][3].ones, (4, 0))
        self.assertEqual(trace[16][3].ones, (4, 0, 2))
        self.assertEqual(trace[16][2].count("1"), 3)

    def test_reject(self):
        self.assertRaises(ValueError, TEN.compile, "1")
        self.assertRaises(ValueError, rotating, TEN.program, ((0,), (3, 2)))
        self.assertRaises(ValueError, Compiler(SOURCE, ((),)*5, TEN.aligned).validate)


if __name__ == "__main__":
    unittest.main()
