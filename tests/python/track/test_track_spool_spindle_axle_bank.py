"""The first high byte and the later register edits share one physical row."""

import itertools
import unittest

from research.general.orbits.orbits import EXE
from research.general.weighted.weighted import reference
from research.track.spool import spindle_axle_bank as bank


def expected(program, b, change=None):
    b ^= change == -1
    states = str(b)
    for i, (op, d) in enumerate(program):
        b ^= change == i
        b = (op >> (2*b+d)) & 1
        states += str(b)
    return states, str(b ^ (change == len(program)))


class Bank(unittest.TestCase):
    def test_truth_table(self):
        for f, d, q in itertools.product(range(16), range(2), range(2)):
            script = bank.command(f, d)
            self.assertEqual(len(script), 10)
            self.assertEqual(script[3], "M" if d else "A")
            self.assertEqual(reference(script[1:], q), ((f >> (2*q+d)) & 1, 0))

    def test_literal_isolation(self):
        program = [(6, 1), (15, 1), (5, 0)]
        for i, (op, d) in enumerate(program):
            a = bank.layout("00100", "1", program)
            other = program[:i]+[(op, 1-d)]+program[i+1:]
            b = bank.layout("00100", "1", other)
            j = a.register-2954*i-998
            self.assertEqual(a.row[j+116], d)
            self.assertEqual(b.row[j+116], 1-d)
            self.assertEqual(a.row.start, b.row.start)
            delta = [a.row.start+k for k, (u, v) in enumerate(zip(a.row.data, b.row.data, strict=True))
                     if u != v]
            self.assertTrue(delta)
            self.assertTrue(all(j <= site < j+326 for site in delta))

    def test_input_errors(self):
        for program in [[(-1, 0)], [(16, 0)], [(4, 2)]]:
            with self.assertRaises(ValueError):
                bank.layout("00100", "1", program)
        for change in (-2, 2):
            with self.assertRaises(ValueError):
                bank.replay("00100", "1", [(6, 0)], change=change)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the full record bank")
    def test_records_and_edits(self):
        for program in [[(6, 1), (14, 0), (8, 1)], [(f, f % 2) for f in range(16)], []]:
            for b in range(2):
                for change in {None, -1, 0, len(program)//2, len(program)}:
                    result = bank.replay(f"00{b}00", "101", program, change=change)
                    self.assertEqual((result.states, result.output), expected(program, b, change))
                    self.assertEqual(result.guards, "".join(str(1-int(v)) for v in result.states))
                    self.assertEqual(result.before, str(b))
                    self.assertEqual(result.input_bits, "".join(str(d) for _, d in program))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the stationary detector")
    def test_detector(self):
        for change in (None, 0):
            t = bank.replay("00100", "1", [(6, 0)], detector=True, change=change)
            self.assertEqual(t.cutoff, 538498)
            self.assertEqual(t.alarm, t.cutoff if change is None else None)


if __name__ == "__main__":
    unittest.main()
