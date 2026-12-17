from itertools import product
import unittest

from research.general.recurrent_program import recurrent_program as rp


class ProgramTests(unittest.TestCase):
    program = ("10", "01", "11", "00")

    def test_tails(self):
        base = rp.seed(self.program, 0, 0)
        self.assertEqual(len(base.left), 12238)
        self.assertEqual(base.right, "0")
        for a, b in product((0, 1), repeat=2):
            row = rp.seed(self.program, a, b)
            self.assertEqual(row.start, base.start)
            self.assertEqual(row.left, base.left)
            self.assertEqual(row.data[:-256], base.data[:-256])
            self.assertEqual((row[21], row[32]), (a, b))
            for i in range(256):
                if i not in (21, 32):
                    self.assertEqual(row[i], base[i])

    def test_program(self):
        for a, b in product((0, 1), repeat=2):
            row = rp.seed(self.program, a, b)
            for edit in (None, 0, 1, 2, 3, 5):
                g = 1-(a & b)
                for v in rp.replay(row, 8, edit):
                    q = self.program[v.i] if v.i < len(self.program) else "01"
                    self.assertEqual(v.choice, q)
                    self.assertEqual(v.inputs, (1, 0, 1-g))
                    self.assertEqual(v.output, g ^ (edit == v.i))
                    g = int(q[v.output])

    def test_parity(self):
        code = rp.parity_program("101")
        row = rp.seed(code, 1, 1)
        self.assertEqual([v.output for v in rp.replay(row, 7)], [0, 1, 1, 0, 0, 0, 0])
        self.assertEqual([v.output for v in rp.replay(row, 7, 1)], [0, 0, 0, 1, 1, 1, 1])
        self.assertEqual([g for _, g in rp.reference(code, 1, 1, 7)], [0, 1, 1, 0, 0, 0, 0])

    def test_empty(self):
        for a, b in product((0, 1), repeat=2):
            row = rp.seed([], a, b)
            self.assertEqual(len(row.data), 272 + 256)
            self.assertTrue(all(v.output == 1-(a & b) for v in rp.replay(row, 16)))


if __name__ == "__main__":
    unittest.main()
