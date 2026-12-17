"""Independent single-orbit checks for the stationary trit."""

import itertools
import unittest

from research.double_tape.three.double_tape_three import Branch, CODE, NEXT, emit, install, tape, trace


class Three(unittest.TestCase):
    def test_command_pair_and_header(self):
        self.assertEqual(CODE[1] ^ CODE[2], 1 << 25)
        keys = (0, 2, 0, 1, 1)
        low = tape(keys)
        self.assertEqual(len(low), 404 * len(keys))
        self.assertEqual(low, tape(keys, "python"))
        rows = [install(low, q) for q in range(3)]
        for q, changed in [(0, {-2}), (1, {7, 9})]:
            self.assertEqual({i for i in range(-2-len(low), 40)
                              if rows[q][i] != rows[2][i]}, changed)

    def test_turns_and_exteriors(self):
        for q in range(3):
            for key in range(3):
                self.assertEqual(trace([key], q, "python", left="010", right="10111"),
                                 [q, NEXT[key][q]])
            self.assertEqual(trace((), q), [q])
            self.assertEqual(trace([0]*6, q, left="101", right="111"),
                             [(i+q) % 3 for i in range(7)])

    def test_uniform_duration(self):
        for table in itertools.product(range(3), repeat=3):
            keys = emit(table)
            self.assertEqual(len(keys), 5)
            self.assertEqual(tuple(trace(keys, q)[-1] for q in range(3)), table)

    def test_every_conditional_instruction(self):
        count = 0
        for a, b, c, d, e in itertools.product(range(3), repeat=5):
            if b == c:
                continue
            count += 1
            branch = Branch(a, b, c, d, e)
            low, high = (branch.commands(p) for p in (False, True))
            self.assertEqual([i for i in range(11) if low[i] != high[i]], [5])
            for keys, p in [(low, False), (high, True)]:
                for q in range(3):
                    result = q
                    for k in keys:
                        result = NEXT[k][result]
                    self.assertEqual(result, branch.apply(p, q))
        self.assertEqual(count, 162)

    def test_same_orbit_conditional_edit(self):
        tail = emit((1, 2, 0))
        for branch in (Branch(1, 2, 0, 0, 1), Branch(2, 0, 2, 0, 1)):
            keys = branch.commands(False) + tail
            for q in range(3):
                for flips in ((), (5,)):
                    r = trace(keys, q, left="11", right="01", flips=flips)
                    self.assertEqual(r[11], branch.apply(bool(flips), q))
                    self.assertEqual(r[16], (r[11]+1) % 3)

    def test_validation(self):
        with self.assertRaises(ValueError):
            emit((0, 1, 3))
        with self.assertRaises(ValueError):
            Branch(1, 0, 0, 1, 2)
        with self.assertRaises(ValueError):
            trace([0], 1, flips=[0])
