"""Independent arithmetic and one-site changes on the serial subtraction row."""

from itertools import product
import unittest

from research.general.lamp_stop import borrow
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class Borrow(unittest.TestCase):
    def test_all_small_operands(self):
        for bits, g, stride in product(words(5), (0, 1), (2, 3)):
            j = len(bits)-4
            r = borrow.replay(bits, g, stride=stride, j=j, left="001", right="101", backend="python")
            self.assertEqual(r.trace.incoming, borrow.program(bits, stride))
            value = int(bits[::-1] or "0", 2)
            self.assertEqual(int(r.result[::-1] or "0", 2)+g, value+(r.borrow << len(bits)))
            self.assertEqual(r.borrow, int(value == 0 and g))
            a = borrow.load(bits, g, stride=stride, j=j)
            b = borrow.load(bits, 1-g, stride=stride, j=j)
            self.assertEqual([k for k in range(a.start, j+2) if a[k] != b[k]], [j+stride-2])

    def test_cut_is_exact_installation(self):
        bits = "000101011101"
        row = borrow.load(bits, 1, left="11", right="10")
        for i in range(len(bits)+1):
            t = 3*i
            g = int("1" not in bits[:i])
            expected = borrow.load(bits[i:], g, j=-t)
            actual = list(row.cone(expected.start, 1-t, t))[-1]
            self.assertEqual("".join(map(str, actual)), expected.data)

    def test_borrow_and_difference_intervention(self):
        for bits in ("0000101", "1001010", "1111111", "0000000"):
            base = borrow.replay(bits, backend="python")
            for i, q in enumerate(bits):
                g = int("1" not in bits[:i])
                for phase in (0, 1):
                    t = 3*i+phase
                    other = borrow.replay(bits, backend="python", flip=(t, 1-t))
                    self.assertEqual(other.trace.incoming, base.trace.incoming)
                    self.assertEqual(other.trace.outgoing[:t+1], base.trace.outgoing[:t+1])
                    if phase == 1:
                        self.assertEqual(other.trace.outgoing[t+1], q+str(1-g))
                    start = i+phase
                    next_g = int(not g and (phase == 0 or q == "0"))
                    rest = borrow.replay(bits[start:], next_g, backend="python")
                    self.assertEqual(other.result, base.result[:start]+rest.result)
                    self.assertEqual(other.borrow, rest.borrow)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for long replay")
    def test_native_long(self):
        bits = "0"*2047+"1"+"100101"*128
        r = borrow.replay(bits, j=77)
        self.assertEqual(r.trace.incoming, borrow.program(bits))
        self.assertEqual(r.result, "1"*2047+"0"+bits[2048:])
        self.assertEqual(r.borrow, 0)
