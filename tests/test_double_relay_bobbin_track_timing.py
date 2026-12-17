"""Independent command-level checks for the preterminal Track signatures."""
import unittest

from research.general.rule30.rule30 import words
from research.track.signal.track_signal import body, trace, turn


TEN = "1"+"0"*9


class TimingTests(unittest.TestCase):
    def test_every_command(self):
        for p in words(2):
            if not p:
                continue
            for w in words(5):
                end = None
                for j, tape in trace(p, w, 500):
                    n = body(tape)
                    self.assertEqual(n % 2**24 == 1024, tape == TEN)
                    self.assertEqual(j % 4 == 2 and n % 2**20 == 1024, tape == TEN)
                    if tape == TEN:
                        self.assertIn(j % 8, (2, 6))
                        expected = j+(30 if j % 8 == 2 else 10)
                        if end is not None:
                            self.assertEqual(expected, end)
                        end = expected
                    if end is not None:
                        self.assertEqual(tape == "", j >= end)

    def test_sharp(self):
        p = "00100"
        for w, rank, phase, width in (("0010100000", 190, 6, 19), ("0100100000", 72, 0, 23)):
            j, tape = list(trace(p, w, rank))[-1]
            self.assertEqual((j, j % 8), (rank, phase))
            self.assertNotEqual(tape, TEN)
            self.assertEqual(body(tape) % 2**width, 1024)
            self.assertEqual(body(tape) % 2**(width+1), 1024+2**width)
            state = False, w
            for _ in range(3):
                state = turn(p, state)
            self.assertEqual(state, (False, p))
            self.assertEqual(turn(p, turn(p, state)), state)

    def test_zero_tail(self):
        for p in ("0", "1", "101"):
            for n in range(1, 16):
                samples = list(trace(p, "0"*n, 40*n+1))
                self.assertEqual(samples[-1], (40*n, ""))
                self.assertEqual(samples[-31][1], TEN)
                self.assertEqual(samples[-21][1], "1"+"0"*7)
                self.assertEqual(samples[-11][1], TEN)
