from itertools import product
from unittest import TestCase

from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State
from research.two_six.valve.two_six_valve import evolve
from research.two_six.valve_rotor.two_six_valve_rotor import (SITES, TABLE, alarm, block, compile_row, frame,
                                 head, period, pulses, read)


class SixValveRotorTest(TestCase):
    def test_finite_cones(self):
        for x, y in product((0, 1, 5), repeat=2):
            row = compile_row(x, y)
            for t, cells in enumerate(row.cone(row.start, 18, 8)):
                if t in SITES:
                    image = frame(row, t)
                    self.assertEqual(tuple(image[i] for i in range(row.start, 11)),
                                     cells[t:t+len(row.data)])
                v = sum(cells[t-row.start+i] << i for i in range(11))
                self.assertEqual(v, evolve(head(x, y), t))
                self.assertEqual(alarm(v), bool(t == 7 and x and not y))

    def test_all_configurations(self):
        for x, y in product((*range(14), 8193, 2**150+7), repeat=2):
            row = compile_row(x, y)
            q = State(0, x, y)
            w = max(1, max(x, y).bit_length())
            self.assertEqual(len(row.data), 17*(w+2)+11)
            self.assertLessEqual(period(w), 64*(8*max(1, x, y))**12)
            for t in SITES:
                snapshot, width = read(frame(row, t), t)
                self.assertEqual((snapshot, width), (q, w))
                if q.pc == 4:
                    self.assertEqual((t, x > 0, y), (7, True, 0))
                    break
                q = q.step(TABLE)
            else:
                self.assertEqual(q, State(0, x, y))

    def test_independent_bits(self):
        for x, y in product((0, 1), repeat=2):
            row = compile_row(x, y, width=4)
            base = compile_row(0, 0, width=4)
            self.assertEqual([i for i in range(row.start, 11) if row[i] != base[i]],
                             ([4] if y else [])+([8] if x else []))
        for a, b, x, y in product((0, 1), repeat=4):
            hi = block(a, b) << 17
            for t in SITES:
                q = evolve(hi | block(x, y), t)
                self.assertEqual((q & 1, q >> 5 & 1), (x, y))
                self.assertEqual(q >> 1 & 1, q >> 2 & 1)
                last = evolve(hi | 10, t)
                self.assertNotEqual(last >> 1 & 1, last >> 2 & 1)

    def test_alarm_and_edits(self):
        for x, y in product((0, 1), repeat=2):
            v = head(x, y)
            self.assertEqual(evolve(v, 64), v)
            for short in (False, True):
                self.assertEqual(pulses(v, 192, short), [7, 71, 135] if x and not y else [])
            u = evolve(v, 6)
            self.assertEqual((u & 1, u >> 1 & 1, u >> 2 & 1), (1, y, 1-x))
            for a, b in product((0, 1), repeat=2):
                edited = (u & ~6) | (a << 1) | (b << 2)
                self.assertEqual(evolve(edited, 1) & 1, int(not (a or b)))
        self.assertEqual(pulses(evolve(head(1, 0), 6) ^ 4, 192), [])
        self.assertEqual(pulses(evolve(head(1, 1), 46) ^ 4, 192), [1, 65, 129])
        self.assertEqual(pulses(evolve(head(0, 0), 6) ^ 256, 192), [39, 103, 167])

    def test_right_half_minimum(self):
        traces = [(x, y, t, evolve(head(x, y), t))
                  for x, y in product((0, 1), repeat=2) for t in range(64)]
        z = evolve(head(1, 0), 7)
        for i in range(12):
            width = 7 if i == 0 else 6
            hits = [(x, y, t) for x, y, t, v in traces if not ((v ^ z) >> i) % (1 << width)]
            self.assertGreaterEqual(len(hits), 2)

    def test_stop_word_required(self):
        row = compile_row(3, 4)
        with self.assertRaises(ValueError):
            read(Row(row.data[17:], row.start+17), 0)
        with self.assertRaises(ValueError):
            compile_row(3, 4, width=2)
