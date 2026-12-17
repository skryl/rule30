import itertools
import unittest

from research.two.quotient.two_quotient import pack
from research.two_ray.overview.two_ray import EXAMPLE, State
from research.two_six.overview import two_six as six


def weight(digits):
    return sum(d*6**i for i, d in enumerate(digits))


class ScanTests(unittest.TestCase):
    def compare(self, table, state, steps):
        lines = six.rows(table)
        record = six.initial(table, state)
        z = len(table)*pack(state.x, state.y)+state.pc
        width = state.x+state.y+1
        for k, tape in enumerate(six.trace(table, state, steps)):
            pc, digits = record
            self.assertEqual(pc, state.pc)
            self.assertEqual(weight(digits), pack(state.x, state.y))
            self.assertEqual(z, len(table)*weight(digits)+pc)
            self.assertEqual(len(digits), width+k)
            self.assertTrue(all(0 <= d < 6 for d in digits))
            self.assertEqual(tape, (0,)*k+(pc+6, *digits)+(0,)*(2*(steps-k)))
            state = state.step(table)
            z = six.advance(lines, z)
            record = six.step(table, record)

    def test_all_low_and_neighbor_digits(self):
        for mode, a, b in [("twice", 2, 1), ("triple", 3, 1),
                           ("half", 1, 2), ("third", 1, 3), ("stay", 1, 1)]:
            for digits in itertools.product(range(6), repeat=3):
                new = six.sweep(mode, digits)
                self.assertEqual(len(new), 4)
                self.assertTrue(all(d < 6 for d in new))
                self.assertEqual(weight(new), a*weight(digits)//b)

    def test_all_two_label_programs(self):
        ops = [("halt",)]
        for name in ("X", "Y"):
            ops.extend(("inc"+name, q) for q in range(2))
            ops.extend(("dec"+name, i, j) for i, j in itertools.product(range(2), repeat=2))
        for table in itertools.product(ops, repeat=2):
            for q, x, y in itertools.product(range(2), repeat=3):
                self.compare(table, State(q, x, y), 5)

    def test_row_shape(self):
        table = (("incX", 0), ("incY", 0), ("decX", 4, 1), ("decY", 3, 2), ("halt",))
        lines = six.rows(table)
        self.assertEqual(len(lines), 30)
        self.assertEqual(sum(line is None for line in lines), 6)
        self.assertEqual({a for a, b in filter(None, lines)}, {10, 15, 30, 60, 90})
        for a, b in filter(None, lines):
            self.assertTrue(0 <= b < a)

    def test_stationary_halt_label_after_arrival(self):
        self.compare(EXAMPLE, State(0, 2, 1), 15)
        for k, tape in enumerate(six.trace(EXAMPLE, State(0, 2, 1), 15)):
            self.assertEqual(tape[k] == 9, k >= 6)

    def test_growing(self):
        self.compare((("incY", 1), ("incX", 0)), State(1, 0, 11), 200)

    def test_prefixes(self):
        for tape in six.trace(EXAMPLE, State(0, 4, 5), 15):
            answer = six.turn(EXAMPLE, tape)
            for i in range(len(tape)+1):
                self.assertEqual(six.turn(EXAMPLE, tape[:i]), answer[:i])

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            six.rows((("incX", 1),))
        with self.assertRaises(ValueError):
            six.initial(EXAMPLE, State(0, 1, -1))
        with self.assertRaises(ValueError):
            six.turn(EXAMPLE, (10,))
        with self.assertRaises(ValueError):
            list(six.trace(EXAMPLE, State(0, 1, 0), -1))
