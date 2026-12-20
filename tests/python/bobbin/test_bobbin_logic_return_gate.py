from itertools import product
from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_gate import build, replay
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load


class GateTests(TestCase):
    def test_pulse_and_program(self):
        for x, y in (('10', '1001'), ('', '10'), ('1010110011', '')):
            lengths = set()
            for p, q in product(range(2), repeat=2):
                report = replay(x, y, p, q)
                lengths.add((report.width, report.packet_length))
                self.assertEqual(report.marker_index, 0 if p and q else report.packet_length)
                self.assertEqual(report.phase, 0)
                self.assertEqual(report.tape, load(y if p and q else x))
            self.assertEqual(len(lengths), 1)

    def test_example(self):
        report = replay('10', '1001', 1, 1)
        self.assertEqual(report.width, 291508446746)
        self.assertEqual(report.packet_length, 5040)
        self.assertEqual(report.commands, 816842009585)

    def test_bad_program(self):
        with self.assertRaises(ValueError):
            build('2', '01', 1, 0)
        with self.assertRaises(ValueError):
            build('1', '0', 2, 0)
