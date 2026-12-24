"""A common timer for three independent input pins, from literal initial rows."""
from itertools import product
from unittest import TestCase, skipUnless

from research.bobbin.relay.bobbin_relay_rail_twenty_three_strike_dial import (
    cropped, prepare, replay,
)
from research.general.orbits.orbits import EXE, sample


class StrikeDialTests(TestCase):
    def test_encoding(self):
        for n in (1, 2, 3, 11):
            timer = prepare(n)
            self.assertGreaterEqual(timer.end, 92*n)
            self.assertEqual(len(timer.east), 184*n)
            base = timer.load(0, 0, 0)
            for bits in product((0, 1), repeat=3):
                row = timer.load(*bits)
                self.assertEqual((row.left, row.right, row.start), ("0", "0", -7))
                self.assertEqual(row.data[3:], timer.east)
                changes = tuple(row[i] ^ base[i] for i in (-5, -6, -7))
                self.assertEqual(changes, bits)

    def test_scalar_gate(self):
        timer = prepare(1)
        for s, a, b in product((0, 1), repeat=3):
            row = timer.load(s, a, b)
            _, trace = sample(row, [(t, t-7, 3) for t in range(94)], "python")
            self.assertEqual([t for t in range(46, 93)
                              if trace[t][2] != trace[t-46][2]], [92])
            self.assertEqual(int(trace[93][0]), b ^ (s & a))

    @skipUnless(EXE.is_file(), "make orbit_fast for the full carrier checks")
    def test_carrier_and_rows(self):
        for n in (1, 2, 3, 11):
            timer = prepare(n)
            _, runs = replay(timer)
            self.assertEqual(len(runs), 8)
            for (s, a, b), trace in runs.items():
                self.assertEqual(len(trace), 92*n+2)
                self.assertEqual(int(trace[-1][0]), b ^ (s & a))
            if n == 11:
                self.assertEqual(timer.end, 13473)
                self.assertEqual((timer.data_sign, timer.target_sign), (1, 1))

    def test_invalid(self):
        for n in (-1, 0):
            with self.assertRaises(ValueError):
                prepare(n)
        with self.assertRaises(ValueError):
            cropped(2, 183)
        with self.assertRaises(ValueError):
            prepare(1).load(1, 2, 0)
