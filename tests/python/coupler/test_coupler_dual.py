import unittest
from itertools import product

from research.coupler.cell.coupler_cell import BOARD, board
from research.coupler.dual.coupler_dual import LEFT, TARGET, advance, compile_row, project, side, verify
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class DualTests(unittest.TestCase):
    def test_triangles(self):
        for digits in product("012", repeat=6):
            text = "".join(digits)
            current = text
            cells = ""
            for n in range(6):
                cells = str(int(current[0] == "0")) + cells
                self.assertEqual(project(text, n), (current, cells))
                current = advance(current)
        with self.assertRaises(ValueError):
            compile_row("11")
        with self.assertRaises(ValueError):
            compile_row("11x2")

    def test_unarmed_start(self):
        row = Row(f"{0x202:b}"[::-1], 14, LEFT, "0")
        _, word = side(row, 99)
        self.assertEqual(project(word, 99)[0], TARGET*9)
        for right in ("0", "01", "110001010"):
            _, built = verify(word, right)
            self.assertEqual(built.data, row.data.ljust(100, "0"))
            _, lines = sample(built, [(t, 14, 4) for t in (0, 11)])
            self.assertEqual(lines[0], "0100")
            self.assertIn(lines[1], ("0101", "0111"))

    def test_long(self):
        row = board(BOARD)
        n = 22*272+55
        _, word = side(row, n)
        _, built = verify(word, "1001")
        self.assertEqual(built.data, row.data.ljust(n+1, "0"))
