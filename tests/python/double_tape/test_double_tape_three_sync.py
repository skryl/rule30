"""Full pattern tests for the stationary trit without strobing."""

import itertools
import unittest

from research.double_tape.three.double_tape_three import NEXT
from research.double_tape.three_sync.double_tape_three_sync import CYCLE, detector, hits, opcode, patch


class Synchronized(unittest.TestCase):
    def test_library(self):
        for f in itertools.product(range(3), repeat=3):
            keys = opcode(f)
            self.assertEqual(len(keys), 8)
            self.assertEqual(keys[:2], (0, 1))
            self.assertNotIn((0, 1), zip(keys[1:], keys[2:] + (0,)))
            for q in range(3):
                r = q
                for k in keys:
                    r = NEXT[k][r]
                self.assertEqual(r, f[q])

    def test_all_ticks(self):
        program = [(1, 2, 0), (2, 1, 0), (2, 0, 2)]
        for q in range(3):
            x = patch(program, q, left="1010", right="11101")
            states = [q]
            for f in program:
                states.append(f[states[-1]])
            for z in range(3):
                self.assertEqual(len(detector(z)), 407 + 10*z)
                self.assertEqual(hits(x, z, CYCLE*len(program)),
                                 [CYCLE*i for i, r in enumerate(states) if r == z])

    def test_lookahead(self):
        for z in range(3):
            self.assertEqual(hits(patch([], z, "python"), z, 0), [0])
