import unittest
from itertools import product

from research.quick_library.train import quick_library_train as train
from research.quick_library.train import quick_library_train_program as program


class Records(unittest.TestCase):
    def test_exact_phases(self):
        train.validate()

    def test_layout(self):
        row = train.seed("100", "011")
        self.assertEqual(row.start, -600)
        for i, a, b in [(0, 1, 0), (1, 0, 1), (2, 0, 1), (-3, 0, 0), (9, 0, 0)]:
            self.assertEqual((row[212-300*i], row[214-300*i]), (a, b))
        self.assertEqual(row.left[::-1], row.right)
        self.assertEqual(train.seed("", "").data, "")

    def test_station(self):
        for left, right in [("", ""), ("1100", "0011"), ("01101001", "11101100")]:
            _, out, hits = train.replay(left, right)
            pairs = train.inputs(left, right)
            self.assertEqual(out, [(300*j+7, a & b, a ^ b)
                                   for j, (a, b) in enumerate(pairs)])
            self.assertEqual(hits, [300*j+7 for j, p in enumerate(pairs) if p == (1, 1)])
        self.assertEqual(train.replay("11", "01", backend="python")[1:],
                         train.replay("11", "01")[1:])

    def test_single_selected_edit(self):
        for i, k in product(range(4), (0, 2, 15)):
            x, y = train.PAIRS[i]
            cell, out = train.compare("0011", "0101", i, k)
            self.assertEqual(cell, -300*i+15*k+(213 if x else 215))
            self.assertEqual(out[1:], [str(1-y), str(x & (1-y))])

    def test_invalid(self):
        self.assertRaises(ValueError, train.record, 1, 2)
        self.assertRaises(ValueError, train.seed, "1", "")
        self.assertRaises(ValueError, train.replay, "1", "0", extra=-1)


class Program(unittest.TestCase):
    def test_program_tables(self):
        program.check_table()

    def test_program_replay(self):
        for a, b in train.PAIRS:
            commands = [(g, a, b) for g in range(16)]
            self.assertEqual(program.replay(commands)[1],
                             [g >> (2*a+b) & 1 for g in range(16)])
        commands = [(6, 1, 0), (7, 1, 1), (8, 0, 1)]
        self.assertEqual(program.replay(commands, backend="python")[1], [1, 0, 0])
        self.assertEqual(program.replay([])[1], [])

    def test_program_layout(self):
        for g in range(16):
            row = program.seed([(g, 1, 0)])
            self.assertEqual(row.start, 0)
            self.assertEqual(row.left[::-1], row.right)
            self.assertEqual((row[229], row[464]), (1, 0))
            self.assertEqual(sum(row[j] << k for k, j in enumerate(program.OP)), g)
        self.assertRaises(ValueError, program.record, 16, 1, 1)
