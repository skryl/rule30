import unittest
from itertools import product

from research.coupler.stripe_select import coupler_stripe_select_filter as gate


class RegisterFilter(unittest.TestCase):
    def test_all_inputs(self):
        _, table = gate.table(2)
        self.assertEqual(sum(value for pulse, value in table.values()), 5)
        for (x, y, a, b), (p, value) in table.items():
            self.assertEqual(p, x & (1-y))
            self.assertEqual(value, a if p else (1-a) & b)

    def test_every_alignment(self):
        delays = set()
        for ops in [(), ("keep",), ("toggle", "read"), ("set", "zero", "read")]:
            for w in [(), (1,)]:
                for a, b in product((0, 1), repeat=2):
                    row, t, _ = gate.prepare(ops, w, a, b)
                    delays.add(t-66*len(ops)-67)
                    self.assertEqual(row.left, gate.bank.WEST)
                    self.assertEqual(t % 4, gate.PHASES[len(w)])
                    _, pulse, state, trace = gate.replay(ops, w, a, b)
                    self.assertEqual(trace[16 << len(w)], state[1] & (state[0] == pulse))
        self.assertEqual(delays, {0, 1, 2, 3})

    def test_program_inputs_and_stages(self):
        program = tuple(gate.PATTERNS)
        lower = (0,)
        base, _, _ = gate.prepare(program, lower, 0, 0)
        for a, b in product((0, 1), repeat=2):
            row, _, _ = gate.prepare(program, lower, a, b)
            self.assertEqual(row.data[:-4], base.data[:-4])
            self.assertEqual(row.data[-4:], f"{a}1{b}{b}")
            gate.replay(program, lower, a, b)

    def test_errors(self):
        for ops, w in [(("absent",), ()), ((), (0, 1, 0)), ((), (2,))]:
            with self.assertRaises(ValueError):
                gate.prepare(ops, w, 0, 0)
        with self.assertRaises(ValueError):
            gate.prepare((), (), 2, 0)
