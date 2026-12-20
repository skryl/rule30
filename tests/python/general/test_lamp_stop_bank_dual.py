"""Independent command-level checks for the two-decrement board."""

from itertools import product
import unittest

from research.general.grid_revisit import grid_revisit_phase_wheel as wheel
from research.general.lamp_stop import bank_decrement, bank_dual, bank_high, bank_sift
from research.general.lamp_stop.bank import encode


def execute(program, initial):
    for op in program:
        initial = wheel.transition(initial, op)
    return initial


class DualBank(unittest.TestCase):
    def test_no_parity_in_installer(self):
        zero, one = (bank_decrement.program(v) for v in "01")
        self.assertEqual(zero[8:], one[8:])
        self.assertNotEqual(zero[:8], one[:8])
        for size in range(6):
            for values in product("01", repeat=size):
                word = "".join(values)
                ops = bank_decrement.program(word)
                expected = "".join((zero if v == "0" else one)[:16] for v in word)
                self.assertEqual(ops, expected+zero[16:])
                for pos in range(len(word)+1):
                    count = word[:pos].count("1")
                    self.assertEqual(execute(ops[:16*pos], 3),
                                     encode(count % 2, ((count+1)//2) % 2))
                self.assertEqual(execute(ops, 3), int(word.count("1") % 4 == 2))

    def test_equal_width(self):
        for m in range(2, 11):
            for z in range(m-1):
                for x in range(1, (m-z).bit_length()):
                    bits = bank_decrement.bitmap(x, z, m)
                    self.assertEqual(len(bits), m)
                    self.assertEqual(bits.count("1"), 1 << x)
                    self.assertEqual(execute(bank_decrement.program(bits), 3), int(x == 1))
        for invalid in [(0, 0, 4), (3, 0, 4), (1, -1, 4), (1, 2, 3)]:
            with self.assertRaises(ValueError):
                bank_decrement.bitmap(*invalid)
        with self.assertRaises(ValueError):
            bank_decrement.program("1x")
        with self.assertRaises(ValueError):
            bank_decrement.replay(1, erase=1)

    def test_certificates(self):
        for bit in (False, True):
            bank_high.certificate(bit)
            for value in (False, True):
                bank_sift.certificate(bit, value)
            for index in range(4):
                bank_dual.certificate(bit, index)


if __name__ == "__main__":
    unittest.main()
