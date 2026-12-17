from itertools import product
from unittest import TestCase

from research.double_tape_pent.overview.double_tape_pent import (DECODE, ENCODE, LABEL, Loop, _mode, _read, install,
                              literal, replay, table, tape)
from research.general.orbits.orbits import sample
from research.two_feedback.five.two_feedback_five import MAPS, evaluate
from research.two.five_maps.two_five_maps import codes, compile_map


class Pent(TestCase):
    def test_header(self):
        baseline = install("", 4)
        for q, changes in enumerate([[-2], [7, 9], [18, 19], [27, 31], []]):
            row = install("", q, left="110", right="0011")
            self.assertEqual(_read(iter(sample(row, _mode(0), "python")[1]))[0], q)
            self.assertEqual([i-2 for i, (a, b) in enumerate(zip(baseline.data, row.data))
                              if a != b], changes)

    def test_maps(self):
        for values in product(range(5), repeat=5):
            step = table(values)
            self.assertEqual(step.period, 6566)
            plan = compile_map(tuple(ENCODE[values[LABEL[i]]] for i in range(5)))
            self.assertEqual(step.commands, tuple(codes(plan)))
        for q in range(5):
            values = (2, 0, 0, 3, 1)
            record, = replay([table(values)], q, left="111", right="11001")
            self.assertEqual(record, (6566, q, LABEL[q], ENCODE[values[q]], values[q]))
        with self.assertRaises(ValueError):
            table([1, 2])
        with self.assertRaises(ValueError):
            Loop([1 << 19])

    def test_payloads(self):
        steps = [Loop((140453,)*n) for n in (0, 3, 1)]
        self.assertEqual(len(tape(steps)), 3*5836+4*73)
        for q in range(5):
            records = replay(steps, q, left="101", right="01")
            for rec, step in zip(records, steps):
                packet = (LABEL[q]+len(step.commands)) % 5
                self.assertEqual((rec.entered, rec.answer), (LABEL[q], packet))
                q = DECODE[packet]
                self.assertEqual(rec.after, q)

    def test_control_pin(self):
        bits = (1, 0, 0, 1)
        plan = [literal(b) for b in bits]
        self.assertEqual(plan[0].commands[0] ^ plan[1].commands[0], 1 << 18)
        self.assertEqual(plan[0].commands[1:], plan[1].commands[1:])
        row = install(tape(plan), 0)
        sites = [(533+6201*i, -249, 1) for i in range(len(bits))]
        self.assertEqual(tuple(map(int, sample(row, sites)[1])), bits)
        flips = [(t, x) for (t, x, _), b in zip(sites, bits) if b]
        for q in range(5):
            raw = replay(plan, q, right="110", left="101")
            changed = replay([literal(0)]*len(bits), q, flips=flips)
            self.assertEqual(changed, raw)
            for i, rec in enumerate(raw):
                self.assertEqual(rec.tick, 6201*(i+1))
                self.assertEqual(LABEL[rec.after], MAPS[bits[i]][rec.entered])
                self.assertEqual(LABEL[rec.after], evaluate(bits[:i+1], LABEL[q]))
