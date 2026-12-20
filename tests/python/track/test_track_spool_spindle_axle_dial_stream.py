"""Unbounded western operands and switched recurrence on one fixed row."""

import unittest

from research.general.orbits.orbits import EXE
from research.track.spool import spindle_axle_dial_stream as stream


class Stream(unittest.TestCase):
    def test_layout(self):
        cycle = [(1, 0), (3, 1), (6, 1)]
        x = stream.layout("00100", "101", [(4, 0)], cycle)
        self.assertEqual(len(x.row.left), 3*2644)
        self.assertEqual(x.row.right, "0")
        for i in range(21):
            j = x.register-2644*(i+1)-1227
            self.assertEqual(x.row[j], cycle[i % 3][1])
            self.assertEqual(x.row[j-3*2644], x.row[j])
        with self.assertRaises(ValueError):
            stream.layout("00100", "1", [], [])
        with self.assertRaises(ValueError):
            stream.observe(x, -1)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for an infinite control row")
    def test_rotor(self):
        x = stream.layout("00100", "101")
        r = stream.observe(x, 32)
        self.assertEqual(r.literals, "1"*32)
        self.assertEqual(r.stored, r.literals)
        self.assertEqual(r.written, "01"*16)
        self.assertEqual(r.states, "1"+r.written)
        self.assertEqual(stream.observe(x, 6).states, r.states[:7])
        for change in (-1, 0, 9, 30):
            z = stream.observe(x, 32, change=change)
            self.assertEqual(z.stored, r.stored)
            for i, (a, b) in enumerate(zip(r.states, z.states, strict=True)):
                self.assertEqual(a != b, i > change)
            for i, (a, b) in enumerate(zip(r.written, z.written, strict=True)):
                self.assertEqual(a != b, i > change)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for an infinite control row")
    def test_prefix_cycle(self):
        head = [(8, 0), (9, 1)]
        cycle = [(f, f % 2) for f in range(16)]
        x = stream.layout("00100", "1", head, cycle)
        program = head+cycle*2
        states = "1"
        for f, d in program:
            states += str(f >> (2*int(states[-1])+d) & 1)
        r = stream.observe(x, len(program))
        self.assertEqual(r.states, states)
        self.assertEqual(r.literals, "".join(str(d) for _, d in program))
        self.assertEqual(r.stored, r.literals)


if __name__ == "__main__":
    unittest.main()
