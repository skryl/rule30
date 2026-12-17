import itertools
import unittest

from research.two_six.overview import two_six as six
from research.two_six.cell import two_six_cell as cell
from research.two_ray.overview.two_ray import EXAMPLE, State


class CellTest(unittest.TestCase):
    def test_physical_flags(self):
        for k, (base, sites) in enumerate(cell.PARTS):
            for inputs in itertools.product(range(2), repeat=4):
                x, y, z, w = inputs
                seed = cell.Patch(0, 17, cell.part(k, *inputs))
                self.assertEqual(tuple(seed.at(i) for i in sites), inputs)
                self.assertEqual(seed.bits & ~sum(1 << i for i in sites), base)
                first = seed.tick()
                self.assertEqual(first.at(11), not (x or (k == 3 and y)))
                for flag in range(2):
                    edited = first._replace(bits=first.bits ^ ((flag ^ first.at(11)) << 10))
                    yes = (y ^ z, not (z or w) if y else w, y and (z or w), z)[k]
                    no = (w, z, w, w)[k]
                    self.assertEqual(edited.run(7).at(8), yes if flag else no)

    def test_all_independent_neighborhoods(self):
        for op in ("incX", "incY", "decX", "decY", "halt"):
            instr = (op, 0, 0) if op.startswith("dec") else ((op, 0) if op != "halt" else (op,))
            for d, a, b, c in itertools.product(range(6), repeat=4):
                mode = six.select((instr,), 0, d)[1]
                blocks = cell.digit(op, d, a, b, c)
                result = sum(cell.Patch(0, 17, p).run(8).at(8) << k for k, p in enumerate(blocks))
                self.assertEqual(result, six.gate(mode, a, b, c))

    def test_selected_labels_and_digits(self):
        tables = [EXAMPLE, (("incX", 1), ("incY", 0)),
                  (("decY", 1, 2), ("halt",), ("decX", 0, 2)), (("halt",),)]
        for table in tables:
            for pc, x, y in itertools.product(range(len(table)), range(4), range(4)):
                record = six.initial(table, State(pc, x, y))
                for _ in range(8):
                    seed = cell.install(table, record)
                    self.assertEqual(seed.stop, 17*(1+len(table)+3*(len(record[1])+1)))
                    result = cell.decode(seed.run(8), len(table), len(record[1]))
                    record = six.step(table, record)
                    self.assertEqual(result[1:], record)
                    self.assertEqual(result.halt, table[result.pc][0] == "halt")

    def test_changed_branch(self):
        for op, mode in [("decX", "half"), ("decY", "third")]:
            table = ((op, 1, 2), ("halt",), ("incY", 0))
            for x, y in itertools.product(range(4), repeat=2):
                record = six.initial(table, State(0, x, y))
                yes = cell.cycle(table, record, True)
                no = cell.cycle(table, record, False)
                self.assertEqual(yes, (True, 1, six.sweep(mode, record[1])))
                self.assertEqual(no, (False, 2, (*record[1], 0)))
                self.assertEqual(cell.cycle(table, record), yes if (x if op == "decX" else y) else no)

    def test_one_cell_isolated(self):
        table = (("decY", 1, 0), ("halt",))
        for x, y in itertools.product(range(3), repeat=2):
            a = cell.install(table, six.initial(table, State(0, x, y)))
            b = a.tick()
            for j in range(11, a.stop, 17):
                self.assertEqual(b.at(j), y != 0)
            altered = b._replace(bits=b.bits ^ (1 << 10))
            r, s = b.run(7), altered.run(7)
            self.assertNotEqual(r.at(8), s.at(8))
            self.assertTrue(all(r.at(i) == s.at(i) for i in range(25, a.stop, 17)))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            cell.install(EXAMPLE, (0, (2, 6)))
        with self.assertRaises(ValueError):
            cell.cycle(EXAMPLE, (1, (4,)), False)
