"""Every unary Boolean action on an ordinary, reusable, one-cell register."""

from itertools import product
from random import Random
import unittest

from research import REPO_ROOT
from research.general.orbits.orbits import EXE
from research.hidden_tile.follow.hidden_tile_follow_unary import (
    PLATES, WIDTH, decode, install, position, replay, slot,
)
from research.hidden_tile.follow.hidden_tile_follow_unary_proof import lean, matrix


class Unary(unittest.TestCase):
    def test_open_certificates(self):
        path = REPO_ROOT/"Rule30"
        self.assertEqual(lean(), (path/"HiddenFollowUnaryCheck.lean").read_text())
        self.assertIn(matrix(), (path/"HiddenFollowSevenMatrix.lean").read_text())
        program = (path/"HiddenFollowUnary.lean").read_text()
        self.assertTrue(all(hex(p) in program for p in PLATES.values()))

    def test_local_opcode(self):
        for op in PLATES:
            row = install(0, 1, 0, op*17)
            self.assertEqual((len(row.left), row.right), (84711, "0"))
            for i in range(17):
                self.assertEqual(decode(row, i), op)
                self.assertEqual(row.data[(16-i)*WIDTH:(17-i)*WIDTH], slot(op, i))
            self.assertEqual(decode(row, 18), "H")

    def test_independent_input(self):
        row = install(1, 0, 1, "HN10")
        evolved = install(1, 0, 1, "HHH0")
        self.assertEqual(row.left, evolved.left)
        self.assertEqual(row.data[:WIDTH], evolved.data[:WIDTH])
        self.assertEqual(row.data[3*WIDTH:], evolved.data[3*WIDTH:])
        self.assertEqual(position(8), (31845, -10431))

    def test_all_transitions(self):
        for op, c in product(PLATES, range(2)):
            d = 1-c
            y = {"0": 0, "1": 1, "N": 1-d, "H": d}[op]
            for engine in ("auto", "packed"):
                self.assertEqual(replay(1, 0, c, op, backend=engine, extra=1)[2], (d, y, y))

    def test_parity_and_writes(self):
        for engine in ("auto", "packed"):
            v = replay(1, 0, 1, "NHNN0H1N", backend=engine, extra=1)
            self.assertEqual(v[1:], ((1, 1), (0, 1, 1, 0, 1, 0, 0, 1, 0, 0)))
            z = replay(1, 0, 1, "NHNN0H1N", backend=engine, flips=(1, 6))
            self.assertEqual(z[2], (0, 1, 0, 1, 0, 0, 0, 1, 0))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_periodic_oscillator(self):
        self.assertEqual(replay(1, 0, 1, "", extra=55, tail="N")[2], (0, 1)*28)
        p = replay(1, 0, 1, "", extra=55, tail="N", flips=(17,))
        self.assertEqual(p[2], (0, 1)*9+(1, 0)*19)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_mixed_long_program(self):
        v = "".join(Random(782).choices("NNHH01", k=63))
        now = [1]
        for op in v:
            now.append({"0": 0, "1": 1, "H": now[-1], "N": 1-now[-1]}[op])
        self.assertEqual(replay(0, 0, 1, v)[2], tuple(now))


if __name__ == "__main__":
    unittest.main()
