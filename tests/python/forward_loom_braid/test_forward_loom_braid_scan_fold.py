from itertools import product
from random import Random
import unittest

from research.forward_loom_braid.scan_fold.forward_loom_braid_scan_fold import address, center, fold, install, readings, replay, slot
from research.general.rule30.rule30 import Row


class TestFold(unittest.TestCase):
    def test_serial_index(self):
        self.assertEqual([center(i) for i in range(8)], [0, -1, 1, -2, 2, -3, 3, -4])
        for j in range(-512, 512):
            s = slot(j)
            self.assertEqual(center(s), j)
            self.assertEqual([address(3*s+i) for i in range(3)], [j-1, j, j+1])

    def test_wrap_and_zeros(self):
        for letters in product("01", repeat=6):
            bits = "".join(letters)
            for p in ("0", bits):
                v = Row(bits, -3, p[::-1], p)
                self.assertEqual(len(replay(v, 3, west="100", east="0011")[1]), 6)
        self.assertEqual(replay(Row("1011", -2, "1101", "1011"), 2)[1], "1110")

    def test_python(self):
        v = Row("1001110100110101", -8)
        self.assertEqual(replay(v, 8, backend="python")[1], "1011011101111111")
        self.assertEqual(replay(v, 8, west="101", east="01")[1], "1011011101111111")
        self.assertEqual(fold(v, 2)[:6], "100010")

    def test_prefix(self):
        v = Row("".join(Random(170).choices("01", k=87)), -49, "110", "1110")
        big = install(v, 40, west="1", east="10111")
        name, cells = replay(v, 40)
        self.assertEqual(len(big.data), 24*6*40+7)
        for radius in (1, 2, 17, 40):
            self.assertEqual(readings(big, radius)[1], cells[40-radius:40+radius])
            self.assertEqual(readings(big, radius)[1], replay(v, radius)[1])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            fold(Row(""), 0)
