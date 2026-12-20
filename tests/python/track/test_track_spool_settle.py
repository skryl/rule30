"""Compare the run-length decision procedure to both literal tag passes."""
import unittest
from itertools import product

from research.track.spool.settle import Tape, check, decide, trace
from research.track.spool.edge import fixed
from research.track.spool.track_spool import X, epoch


class Settle(unittest.TestCase):
    def test_all_small(self):
        for length in range(9):
            for w in map("".join, product("01", repeat=length)):
                for phase, d in product((0, 4), (0, 1, 2, 3, 5)):
                    for tape in trace(w, phase, d):
                        check(tape, d)
                        self.assertTrue(all(a*b < 0 for a, b in zip(tape.runs, tape.runs[1:])))
                    if tape.runs:
                        self.assertGreater(d, 0)
                        self.assertTrue(tape.pure)
                        self.assertEqual(tape.turn(d), Tape(True, True, (tape.runs[0]*d,)))

    def test_known_table(self):
        for w, phase in (("1011101", 4), ("10011101", 4), ("1101111111011", 0)):
            raw = "".join(X[int(c)] for c in w)
            for tape in trace(w, phase):
                self.assertEqual((raw, phase), ("".join(X[int(c)] for c in tape.expand()), tape.phase))
                raw, phase = epoch(*epoch(raw, phase))
        self.assertEqual(decide("10011101"), (True, 6, 0))
        self.assertEqual(decide("1011101"), (False, 4, 2))
        self.assertEqual(decide("", 0), (True, 0, 0))

    def test_sharp_embedding(self):
        for n in range(5):
            for tail in map("".join, product("01", repeat=n)):
                for phase in (0, 4):
                    d = 3
                    w = "".join(("0"+c)*(2**d) for c in fixed(tail, phase, d))
                    self.assertEqual(decide(w)[0], decide("0"+tail, phase)[0])

    def test_big_multiplicity(self):
        d = 10**100
        self.assertEqual(decide("01"*125, 4, d), (False, 1, 125*d))
        self.assertEqual(decide("01"*100, 4, 0)[0], True)

    def test_bad_input(self):
        for w, phase, d in (("2", 4, 2), ("", 3, 1), ("0", 0, -1)):
            with self.assertRaises(ValueError):
                decide(w, phase, d)
