"""Unbounded register reuse, conditional arming and independent XOR operands."""

import unittest

from research import REPO_ROOT
from research.general.grid_revisit import grid_revisit_phase_fork_xor as xor
from research.general.grid_revisit.grid_revisit_phase_fork_xor_proof import lean
from research.general.orbits.orbits import EXE, sample


class Tape(unittest.TestCase):
    def test_certificates(self):
        expected = REPO_ROOT / "Rule30" / "GridRevisitPhaseForkXorCheck.lean"
        self.assertEqual(lean(), expected.read_text())

    def test_operands(self):
        a = xor.install("01", "00")
        b = xor.install("1", "1", "01010")
        for k, bit in enumerate("0101000"):
            self.assertEqual(b[xor.operand(k)], int(bit))
        self.assertEqual(len(b.left), 11022)
        self.assertEqual(a.right, b.right)
        for r in range(b.start-11022, b.start):
            self.assertEqual(b[r], a[r])
            self.assertEqual(a[r], a[r-11022])

    def test_reject(self):
        with self.assertRaises(ValueError):
            xor.replay("0", "0")
        with self.assertRaises(ValueError):
            xor.replay("1", "0", count=2, flip=2)


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class Orbit(unittest.TestCase):
    def test_retained(self):
        for d in (0, 1):
            _, visits = xor.replay("011", "1"+str(d)+"0", count=11)
            for n, v in enumerate(visits):
                self.assertEqual(v.tick, 21506+(4131-34*d)*n)
                self.assertEqual(v.site, 20831-(1380+34*d)*n)
                self.assertEqual((v.cell, v.armed, v.operand), (d, 1-d, 0))

    def test_stream_and_write(self):
        stream = "1001110100"
        for flip in (None, 0, 4, 9):
            _, visits = xor.replay("1", "0", stream, count=13, flip=flip)
            d = 0
            t = 12326
            for n, v in enumerate(visits):
                self.assertEqual((v.tick, v.site), (t, t-675-5511*n))
                self.assertEqual(v.cell, d)
                d ^= n == flip
                self.assertEqual(v.armed, 1-d)
                t += 4097+34*v.armed
                d ^= int((stream+"000")[n])

    def test_no_query(self):
        row = xor.install("000", "101", "11010")
        windows = [(t, t-5511*n, 2) for t in range(0, 20001, 13) for n in range(6)]
        _, data = sample(row, windows)
        for (t, i, _), cells in zip(windows, data, strict=True):
            p = 24+85*((t-i)//5511)
            self.assertEqual(xor.effective(int(cells[::-1], 2)), xor.pair(p+t))


if __name__ == "__main__":
    unittest.main()
