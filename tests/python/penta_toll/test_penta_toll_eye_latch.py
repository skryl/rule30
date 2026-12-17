import re
import unittest
from pathlib import Path

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta_toll.eye_latch.penta_toll_eye_decision import observations, prefix
from research.penta_toll.eye_latch.penta_toll_eye_latch import HOLD, TAIL, XOR, compare, offset, replay, tape


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build both fast runners")
class LatchTest(unittest.TestCase):
    def test_fixed_alarm(self):
        for q in range(2):
            for b in range(2):
                for edited in (False, True):
                    _, seen = observations(q, b, invert=edited)
                    self.assertEqual(seen, (bool(q ^ b ^ edited),)*3)
        self.assertTrue(prefix(4, "auto").endswith(prefix(3, "auto")))
        with self.assertRaises(ValueError):
            prefix(2, "auto")

    def test_lean_seed(self):
        root = Path(__file__).resolve().parents[3]
        source = (root / "Rule30" / "PentaTollEyeLatchWord.lean").read_text()
        blocks = re.findall(r"^  0x([a-f0-9]{128})", source, re.M)
        encoded = int("".join(blocks), 16)
        west = tape((HOLD, XOR), "auto")
        self.assertEqual(len(west), 139074)
        self.assertEqual(encoded, int(west[::-1], 2))
        self.assertIn(f"def east : Nat := {int(TAIL[::-1], 2)}\n", source)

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

    def test_third_launch(self):
        # Each continuation shares its whole control field across the four inputs.
        for operation in (HOLD, XOR):
            program = (HOLD, XOR, operation)
            self.assertTrue(tape(program, "auto").endswith(tape(program[:2], "auto")))
            for q in range(2):
                for b in range(2):
                    _, (x, y, z) = replay(q, b, program=program)
                    self.assertEqual((x.q, x.b, y.q, y.b), (q, b, q ^ b, q))
                    self.assertEqual(z.launch, 4*((q ^ b) if operation == HOLD else b))
