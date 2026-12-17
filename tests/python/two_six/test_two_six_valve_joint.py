from itertools import product
from unittest import TestCase

from research.two_ray.overview.two_ray import State
from research.two_six.valve.two_six_valve import evolve
from research.two_six.valve_joint.two_six_valve_joint import (CUTOFF, PATTERN, SITES, START, block, compile_row,
                                 frame, hits, read, trial)
from research.two_six.valve_rotor.two_six_valve_rotor import TABLE


class SixValveJointTest(TestCase):
    def test_present(self):
        for x, y in product((*range(8), 123, 2**197), repeat=2):
            row = compile_row(x, y)
            width = max(1, max(x, y).bit_length())
            self.assertEqual(len(row.data), 64+19*width)
            q = State(0, x, y)
            for t in SITES:
                self.assertEqual(read(frame(row, t), t), (q, width))
                if q.pc == 4:
                    self.assertEqual((t, x > 0, y), (11, True, 0))
                    break
                q = q.step(TABLE)
            else:
                self.assertEqual(q, State(0, x, y))

    def test_controls_independent(self):
        for x, y in product((0, 1, 4, 2**78+7), repeat=2):
            row = compile_row(x, y)
            self.assertEqual(hits(row), [11] if x and not y else [])
            self.assertEqual(list(trial(row)), list(row.cone(START, START+3, CUTOFF)))
            self.assertEqual(list(row.cone(7, 9, 10))[-1], (1, int(x == 0), int(y > 0)))
            for a, b in product((0, 1), repeat=2):
                windows = list(trial(row, (a, b), ticks=100))
                self.assertEqual(windows[11][3], int(not (a or b)))
                self.assertEqual([i for i, word in enumerate(windows) if word == PATTERN],
                                 [] if a or b else [11])
                self.assertTrue(all(not word[0] for word in windows[CUTOFF:]))

    def test_literals(self):
        base = compile_row(0, 0)
        for x, y in product((0, 1), repeat=2):
            row = compile_row(x, y)
            self.assertEqual([i for i in range(len(row.data)) if row[i] != base[i]],
                             ([11] if x else [])+([13] if y else []))
            for top in (0, block(0, 0), block(0, 1), block(1, 0), block(1, 1)):
                for t in SITES:
                    v = evolve(block(x, y) | (top << 19), t)
                    self.assertEqual((v & 1, v >> 6 & 1), (x, y))
                    self.assertTrue(v >> 9 & 1 or v >> 12 & 1)

    def test_timing_lower_bound(self):
        # A shorter window outside [-2,22] misses the input edit's forward cone.
        target = list(compile_row(1, 0).cone(-2, 24, 11))[-1]
        rows = list(compile_row(0, 0).cone(-2, 24, 25))
        for j in range(25):
            self.assertTrue(any(target[j:j+3] == line[j:j+3] for line in rows))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            compile_row(-1, 0)
        with self.assertRaises(ValueError):
            hits(compile_row(3, 4), (1, 0, 1))
