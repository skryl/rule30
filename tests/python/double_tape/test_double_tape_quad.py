from itertools import product
from unittest import TestCase

from research.double_relay.guard.double_relay_guard import _dense as stepwise
from research.double_tape.quad.double_tape_quad import (ENCODE, LABEL, RELEASE, EXPAND, Loop, _dense,
                              _mode, _read, install, replay, table, tape)
from research.general.orbits.orbits import sample
from research.two.five_maps.two_five_maps import codes, compile_map


class Quad(TestCase):
    def test_initial(self):
        for q in range(4):
            row = install("", q, left="110", right="0011")
            self.assertEqual(_read(iter(sample(row, _mode(0), "python")[1]))[0], q)
        a = install("", 0)
        b = install("", 3)
        self.assertEqual([a.start+i for i, (u, v) in enumerate(zip(a.data, b.data)) if u != v],
                         [-2])

    def test_empty_payload(self):
        for values in product(range(4), repeat=4):
            op = table(values)
            self.assertEqual(op.period, 3330)
            self.assertEqual(tuple(op.decoder[i] for i in LABEL), values)
        for k in range(4):
            values = tuple((i+k) % 4 for i in range(4))
            for q in range(4):
                record, = replay([table(values)], q, left="100011", right="11")
                self.assertEqual(record, (3330, q, LABEL[q], LABEL[q], values[q]))

    def test_variable_length(self):
        program = [Loop((140453,)*n, (3, 1, 2, 0, 2)) for n in [3, 0, 2, 5]]
        self.assertEqual(len(tape(program)), 3330*4+73*10)
        for q in range(4):
            records = replay(program, q, right="1110001", left="101100")
            for record, step in zip(records, program):
                expected = (LABEL[q]+len(step.commands)) % 5
                self.assertEqual((record.entered, record.answer), (LABEL[q], expected))
                q = step.decoder[expected]
                self.assertEqual(record.after, q)

    def test_inverse(self):
        route = tuple(codes(compile_map(tuple(ENCODE[i] for i in (3, 0, 2, 3, 1)))))
        cmds = RELEASE+route+EXPAND
        for suffix in ["0", "11010"*100]:
            self.assertEqual(_dense(cmds, suffix, "python"), stepwise(cmds, suffix, "python"))
        with self.assertRaises(ValueError):
            Loop([], (3, 0))
        with self.assertRaises(ValueError):
            Loop([1 << 19], (0,)*5)
