"""Raw Rule 30 checks for GridProductPipeline and its imports."""

from itertools import product
from math import comb
from random import Random
import unittest

from research.general.grid_product import grid_product as gp
from research.general.grid_wire import grid_wire as g


def words(n):
    return map("".join, product("01", repeat=n))


def toggled(w, i):
    return w[:i] + str(1 - int(w[i])) + w[i + 1:]


def stage(m, p, w, t):
    date = gp.base(m) + t
    return next(g.run(g.packet(m, p, w), date, -2, 7)).advance(date)


class GridProductTest(unittest.TestCase):
    def test_every_seven_cell_window(self):
        for code in range(128):
            x = g.Cone(-2, 4, code)
            q = gp.instruction(x)
            written = x.advance(3)[1]
            self.assertEqual(q.apply(x[1]), written)
            self.assertEqual(q.keep, written ^ x.flip(1).advance(3)[1])
            self.assertEqual(q, gp.instruction(x.flip(1)))
            self.assertEqual(gp.branch(x), 1 - x.step()[3])
            self.assertEqual(q.keep ^ gp.instruction(x.flip(-1)).keep, gp.branch(x))
            self.assertNotEqual(q.keep, gp.instruction(x.flip(-gp.branch(x))).keep)

    def test_every_program_of_three_steps(self):
        schedules = set()
        for tape in words(9):
            schedule = []
            prev = 1
            for _, old, _, op, new in gp.program(0, "110", tape):
                self.assertEqual(old, prev)
                self.assertEqual(op.apply(old), new)
                prev = new
                schedule.append(op)
            schedules.add(tuple(schedule))
        self.assertEqual(len(schedules), 8**3)

    def test_runs_without_control_changes(self):
        rng = Random(30)
        for m, p in product((0, 1, 8), words(3)):
            tape = "".join(rng.choices("01", k=144))
            expected = g.peres(*g.binary(p))[-1]
            for t, old, _, op, new in gp.program(m, p, tape):
                self.assertEqual((t - gp.base(m)) % 3, 0)
                self.assertEqual(expected, old)
                expected = op.apply(old)
                self.assertEqual(expected, new)

    def test_ordinary_address_and_enable(self):
        rng = Random(300)
        for t in range(40):
            w = "".join(rng.choices("01", k=50))
            x = stage(0, "111", w, t)
            a = stage(0, "111", toggled(w, t + 1), t)
            self.assertEqual(x[1], a[1])
            self.assertEqual(gp.branch(x), gp.branch(a))
            self.assertEqual(gp.instruction(x).keep ^ gp.instruction(a).keep, gp.branch(x))
            b = stage(0, "111", toggled(w, t + gp.branch(x)), t)
            self.assertNotEqual(gp.instruction(x).keep, gp.instruction(b).keep)
            self.assertNotEqual(gp.branch(x.step()), gp.branch(x.flip(1).step()))
            c = stage(0, "111", toggled(w, t + 2), t + 3)
            self.assertEqual(gp.branch(x.advance(3)), gp.branch(c))
            self.assertNotEqual(x.advance(3)[1], c[1])

    def test_overlap_on_literal_positions(self):
        rng = Random(31)
        for j in range(1, 17):
            before = "".join(rng.choices("01", k=2 * j - 1))
            f = {}
            for digits in words(3):
                y = stage(0, "101", before + digits, 2 * j)
                _, b, c = g.binary(digits)
                f[y[1], b, c] = y.advance(2)[1]
            self.assertEqual(len(f), 8)
            for a, b in product(range(2), repeat=2):
                self.assertNotEqual(f[a, b, 0], f[a, b, 1])
            self.assertEqual(sum(f[a, b, 0] for a, b in product(range(2), repeat=2)) % 2, 1)

    def test_mixed_response_at_two_consecutive_ticks(self):
        for s in range(8):
            parity = 0
            for bits in words(s):
                w = "010" + "".join("1" + b for b in bits) + "0100"
                t = gp.base(0) + 2
                row = next(g.run(g.packet(0, "100", w), t + 2 * s + 2)).advance(t)
                for a, b in product(range(2), repeat=2):
                    trial = row.replace(1, a).step().replace(1, b)
                    parity ^= trial.advance(2 * s + 1)[1]
            self.assertEqual(parity, comb(2 * s + 1, s + 1) % 2)

    def test_original_inputs_and_eight_later_digits(self):
        parity = 0
        for bits in words(10):
            w = "".join(b + "1" for b in bits[2:])
            parity ^= stage(0, bits[:2] + "0", w, 16)[1]
        self.assertEqual(parity, 1)

    def test_packed_lanes_against_scalar_rows(self):
        variables = [1, 2, 4, 9, 11, 14]
        lanes, _ = gp.lanes(0, "101", variables, 29, -2, 4)
        for n in range(2 ** len(variables)):
            tape = ["0"] * 15
            for j, digit in enumerate(variables):
                tape[digit] = str(n >> j & 1)
            y = stage(0, "101", "".join(tape), 20)
            self.assertEqual([z >> n & 1 for z in lanes], [y[i] for i in range(-2, 5)])

    def test_rank_and_pipeline(self):
        indices = (1, 4, 7)
        for signal in ("branch", "keep"):
            table = gp.matrix(8, 5, signal, indices)
            self.assertEqual(table, [[1, 1, 0], [0, 1, 0], [0, 0, 1]])
        self.assertEqual(gp.matrix(1, 4, "port"), [[1, 1], [0, 1]])

    def test_complete_gate_matrix(self):
        # The largest entry uses 21 variables, spanning 2,097,152 initial words.
        table = gp.matrix(8, 5, "keep")
        for i, row in enumerate(table):
            for j, bit in enumerate(row):
                self.assertEqual(bit, comb(35 + 2 * j, i + j + 3) % 2)
                if j <= i:
                    self.assertEqual(bit, int(i == j))

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            list(gp.program(0, "110", "10"))
        with self.assertRaises(ValueError):
            gp.lanes(0, "000", [1, 1], 2, 0, 2)
        with self.assertRaises(ValueError):
            gp.matrix(3, 2, "branch")


if __name__ == "__main__":
    unittest.main()
