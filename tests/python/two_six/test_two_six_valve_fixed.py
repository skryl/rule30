from itertools import product
from unittest import TestCase

from research.two_ray.overview.two_ray import State
from research.two_six.valve_fixed.two_six_valve_fixed import CUTOFF, PATTERN, START, compile_row, hits, read, trial
from research.two_six.valve_rotor.two_six_valve_rotor import SITES, TABLE, frame


class SixValveFixedTest(TestCase):
    def test_full_configuration(self):
        for x, y in product((*range(8), 123, 2**197), repeat=2):
            row = compile_row(x, y)
            w = max(1, max(x, y).bit_length())
            self.assertEqual(len(row.data), 32+17*(w+1))
            q = State(0, x, y)
            for t in SITES:
                now, width = read(frame(row, t), t)
                self.assertEqual((now, width), (q, w))
                if q.pc == 4:
                    self.assertEqual((t, x > 0, y), (7, True, 0))
                    break
                q = q.step(TABLE)
            else:
                self.assertEqual(q, State(0, x, y))

    def test_stationary(self):
        for x, y in product((0, 1, 4, 17, 2**97+13), repeat=2):
            row = compile_row(x, y)
            self.assertEqual(hits(row), [7] if x and not y else [])
            self.assertEqual(hits(row, edit=True), [7] if not x and not y else [])
            self.assertEqual(list(trial(row)), list(row.cone(START, START+4, CUTOFF)))
            for edit in (False, True):
                data = list(trial(row, edit, ticks=150))
                self.assertEqual([i for i, c in enumerate(data) if c == PATTERN], hits(row, edit))
                self.assertTrue(all(word[1] for word in data[CUTOFF:]))

    def test_decision(self):
        for x, y in product((0, 1, 2), repeat=2):
            row = compile_row(x, y)
            before = list(row.cone(6, 8, 6))[-1]
            self.assertEqual(before, (1, int(y > 0), int(x == 0)))
            for edit in (False, True):
                words = list(trial(row, edit))
                self.assertEqual(words[7][-1], int(((x > 0) ^ edit) and y == 0))

    def test_any_placement_lower_bound(self):
        rows = {(x, y): list(compile_row(x, y).cone(-2, 18, 19))
                for x, y in product((0, 1), repeat=2)}
        # A shorter window outside [-2,15] misses the input edit's tick-seven cone.
        target = rows.pop((1, 0))[7]
        for j in range(18):
            self.assertTrue(any(target[j:j+4] == line[j:j+4]
                                for seq in rows.values() for line in seq))

    def test_negative(self):
        with self.assertRaises(ValueError):
            compile_row(-1, 3)
