from collections import Counter
from itertools import product
import unittest

from research.drum.pitch_logic.drum_pitch_logic import IDENTITY, NAND
from research.drum.pitch_logic_intake_ternary.drum_pitch_logic_intake_ternary import (
    COMMON, ENDINGS, MUX, START, STOP, WIDTH, WORDS, compile_gate, install, label, replay
)
from research.general.orbits.orbits import EXE


class TernaryIntakeTests(unittest.TestCase):
    def test_common_initial_background(self):
        self.assertEqual((len(COMMON), len(START), STOP, WIDTH), (657, 1179, 408, 8588))
        self.assertEqual((len(ENDINGS), len(set(WORDS))), (23, 8))
        reference = install(2, (NAND,), MUX, 0)
        for u in range(8):
            row = install(2, (NAND,), MUX, u)
            self.assertEqual(row.start, reference.start)
            self.assertEqual(row.start+len(row.data), 8581)
            positions = [i for i in range(row.start, 8581) if reference[i] != row[i]]
            self.assertEqual(positions, [i for i, b in zip((15, 54, 92), f"{u:03b}") if b == "1"])

    def test_every_gate_and_output_encoding(self):
        branches = set()
        for table, off, on in product(range(256), range(4), range(4)):
            i, update = compile_gate(table, (off, on))
            branches.add(i)
            for u in range(8):
                self.assertEqual(update[label(i, u)], (off, on)[(table >> u) & 1])
        self.assertEqual(branches, set(range(23)))

    def test_minimum_number_of_four_state_encodings(self):
        # Class sizes partition eight assignments. Count complementary
        # function pairs of minimum weight three or four per encoding.
        best = 0
        for sizes in product(range(1, 6), repeat=4):
            if sum(sizes) != 8:
                continue
            counts = Counter(sum(n for i, n in enumerate(sizes) if (m >> i) & 1) for m in range(16))
            best = max(best, counts[3] + counts[4]//2)
        targets = sum(t.bit_count() in (3, 4, 5) for t in range(256))//2
        self.assertEqual((targets, best), (91, 4))
        self.assertEqual((targets+best-1)//best, len(ENDINGS))

    def test_mux_consumed_by_nand(self):
        for u in range(8):
            a, c, d = map(int, f"{u:03b}")
            bit = c if a else d
            _, (code, gate, out) = replay(2, (NAND,), MUX, u)
            self.assertEqual(code, label(compile_gate(MUX)[0], u))
            self.assertEqual((gate, out), (2*bit+1, 2*(1-bit)+1))

    def test_both_input_lanes_and_later_writes(self):
        invert = (3, 2, 1, 0)
        for u in range(8):
            _, trace = replay(3, (NAND, IDENTITY, invert), 0x96, u, right="10101", emit=(2, 3))
            gate = 2+(u.bit_count() & 1)
            self.assertEqual(trace[1:], [gate, NAND[gate], NAND[gate], invert[NAND[gate]]])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_scalar_and_python(self):
        for u in range(8):
            ref = replay(2, (NAND,), 0xE8, u, "python", "01011")
            fast = replay(2, (NAND,), 0xE8, u, "scalar", "1")
            self.assertEqual(ref[1], fast[1])

    def test_invalid_table_or_operand(self):
        for table in (-1, 256):
            with self.assertRaises(ValueError):
                compile_gate(table)
        for emit in ((1,), (0, 1, 2), (-1, 0), (2, 4)):
            with self.assertRaises(ValueError):
                compile_gate(0, emit)
        for u in (-1, 8):
            with self.assertRaises(ValueError):
                install(2, (), MUX, u)


if __name__ == "__main__":
    unittest.main()
