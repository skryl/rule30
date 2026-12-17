import itertools
import unittest
from research.two_ray.overview.two_ray import EXAMPLE, State
from research.two.quotient.two_quotient import Order, assemble, pack, replay, translate


class Quotient(unittest.TestCase):
    def test_both_exits(self):
        for d, a in itertools.product(range(1, 8), repeat=2):
            program = (Order(d, a, 1, 2), None, None)
            table, entries = assemble(program)
            self.assertEqual(len(table), 3+2*d+a+2+1)
            for n in range(3*d+2):
                (t, pc, value, final) = list(replay(program, 0, n, 1))[-1]
                q, r = divmod(n, d)
                self.assertEqual((pc, value), (2, n) if r else (1, a*q))
                self.assertEqual(final, State(entries[pc], value, 0))
                self.assertEqual(t, n+value+2*q+2)

    def test_all_source_instructions(self):
        for axis, a, b in itertools.product(("X", "Y"), range(3), range(3)):
            for op in [("inc"+axis, a), ("dec"+axis, a, b)]:
                table = (op, ("halt",), ("halt",))
                program = translate(table)
                for x, y in itertools.product(range(4), repeat=2):
                    c = State(0, x, y).step(table)
                    _, pc, n, _ = list(replay(program, 0, pack(x, y), 1))[-1]
                    self.assertEqual((pc, n), (c.pc, pack(c.x, c.y)))

    def test_instruction_count(self):
        program = translate(EXAMPLE)
        path = list(replay(program, 0, pack(2, 1), 10))
        self.assertEqual([m for m, _, _, _ in path], [0, 32, 70, 117, 173, 255, 311])
        self.assertEqual([n for _, _, n, _ in path], [12, 6, 18, 9, 27, 27, 9])
        self.assertEqual(path[-1][-1], State(26, 9, 0))
        self.assertEqual(len(assemble(program)[0]), 28)

    def test_mixed_transfer_loop(self):
        # Both multipliers are nontrivial. Only two ordinary registers are used.
        program = (Order(2, 3, 1, 2), Order(3, 2, 0, 2), None)
        for n in range(17):
            path = list(replay(program, 0, n, 10))
            if n % 2:
                self.assertEqual(path[-1][1:3], (2, n))
            else:
                self.assertEqual([m for _, _, m, _ in path], [n, n*3//2]*5+[n])

    def test_invalid(self):
        for program in [(), (Order(0, 1, 0, 0),), (Order(1, 0, 0, 0),), (Order(1, 1, 1, 0),)]:
            with self.assertRaises(ValueError):
                assemble(program)
        with self.assertRaises(ValueError):
            pack(-1, 0)
