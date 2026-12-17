"""Check both the finite prefix and the continuing stock after the last report."""
import unittest

from research.compass.overview.compass import stock
from research.double_tape.three.double_tape_three import CODE, LEAD, PERIOD, tape
from research.double_tape.three_end.double_tape_three_end import CYCLE, STRIDE, WEST, hits, install, lower, opcode
from research.general.orbits.orbits import sample


class FinitePrograms(unittest.TestCase):
    def test_empty(self):
        row = install([], 2, "python")
        self.assertEqual(row, install([], 2))
        self.assertEqual(hits(row, 2, 8000), [0])
        for i in range(row.start-500, row.start):
            self.assertEqual(row[i], stock(i))
        self.assertEqual(row.start + len(row.data), 22)
        self.assertEqual(row.right, "0")
        with self.assertRaises(ValueError):
            install([], 3)
        with self.assertRaises(ValueError):
            lower([(1, 2)])

    def test_all_reports(self):
        program = [(1, 2, 0), (2, 1, 0), (2, 0, 2)]
        rows = [install(program, q) for q in range(3)]
        self.assertEqual(rows[0].data[:-24], rows[1].data[:-24])
        self.assertEqual(rows[1].data[:-24], rows[2].data[:-24])
        self.assertEqual([rows[0].start+j for j, (a, b) in
                          enumerate(zip(rows[0].data, rows[2].data)) if a != b], [-2])
        for q, row in enumerate(rows):
            self.assertEqual(row.left, WEST)
            self.assertEqual(len(row.data), 98 + STRIDE*(8*len(program) + 1))
            path = [q]
            for f in program:
                path.append(f[path[-1]])
            for z in range(3):
                self.assertEqual(hits(row, z, CYCLE*len(program)+2603),
                                 [CYCLE*j for j, r in enumerate(path) if z == r])

    def test_whole_tail(self):
        program = [(1, 2, 0)]
        keys = opcode(program[0]) + (0, 1)
        row = install(program, 1)
        self.assertEqual(row.data[-len(keys)*PERIOD-24:-24], tape(keys))
        # Capture well beyond the final detector's causal cone. Every
        # cell underneath the last card must have returned to stock.
        extra = 400
        start = row.start-extra
        _, (final,) = sample(row, [((len(keys)-1)*PERIOD, start, -2-start)])
        expected = "".join(str(stock(i)) for i in range(start, -406))
        self.assertEqual(final, expected + LEAD + f"{CODE[1]:026b}"[::-1])
