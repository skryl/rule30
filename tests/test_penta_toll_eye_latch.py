import unittest

from branch import INVERSE_EXE
from orbits import EXE
from penta_toll_eye_latch import HOLD, compare, offset, replay


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build both fast runners")
class LatchTest(unittest.TestCase):
    def test_empty_east(self):
        for q in range(2):
            for b in range(2):
                _, (x,) = replay(q, b, tail="", program=(HOLD,))
                self.assertEqual((x.launch, x.q, x.b), (4*q, q, b))

    def test_two_returns(self):
        name, table = compare()
        if name != "scalar":
            self.assertEqual(table, compare(backend="scalar")[1])
        for (q, b), (x, y) in table.items():
            self.assertEqual((x.launch, x.q, x.b), (4*q, q, b))
            self.assertEqual((y.launch, y.q, y.b), (4*(q ^ b), q ^ b, q))
        for q in range(2):
            self.assertEqual(offset(table[q, 0][0], table[q, 1][0]), 217+12*q)
        for b in range(2):
            self.assertEqual(offset(table[0, b][1], table[1, 1-b][1]), 226+12*b)

    def test_reuse(self):
        for edited in ((0,), (1,)):
            _, table = compare(edits=edited)
            for (q, b), (x, y) in table.items():
                self.assertEqual(x.observed, b)
                self.assertEqual(x.b, b ^ int(0 in edited))
                self.assertEqual(y.q, q ^ x.b)
                self.assertEqual(y.b, y.observed ^ int(1 in edited))
                if 1 in edited:
                    self.assertEqual(y.b, 1-q)
