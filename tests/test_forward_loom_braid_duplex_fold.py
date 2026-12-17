from itertools import product
from random import Random
import unittest

from research.forward_loom_braid.duplex_fold.forward_loom_braid_duplex_fold import install, read, replay, source
from research.general.rule30.rule30 import Row


class DuplexFoldTests(unittest.TestCase):
    def test_both(self):
        v = Row("1001110100110101", -8)
        self.assertEqual(replay(v, 16)[1:], ("1011011101111111", "1111110111000001"))
        self.assertEqual(replay(v, 16, west="101", east="01011")[1:], replay(v, 16)[1:])

    def test_copy(self):
        v = Row("11001011", -4)
        self.assertEqual(source(v, 3), "00101" + "10010" + "01011")
        with self.assertRaises(ValueError):
            source(v, 0)

    def test_small_rings(self):
        for letters in product("01", repeat=5):
            p = "".join(letters)
            v = Row(p, -2, p[::-1], p)
            self.assertEqual(replay(v, 5)[1:], replay(v, 5, backend="python")[1:])

    def test_earlier_outputs(self):
        v = Row("".join(Random(212).choices("01", k=63)), -31, "10010", "1100")
        x = install(v, 63)
        self.assertEqual(len(x.data), 21*5*63+15)
        for k in (1, 2, 8, 37, 46, 63):
            self.assertEqual(read(x, k)[1:], replay(v, k)[1:])
