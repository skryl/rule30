import itertools
import unittest

from research.general.orbits.orbits import sample
from research.watch_head.choice.watch_head_choice import State, control, parse, replay, scan


class Choice(unittest.TestCase):
    def test_every_state(self):
        for data in itertools.product((0, 1), repeat=4):
            s = State(*data)
            for period in (16, 32):
                _, trace = replay(s, period, 16, "011001", left="101")
                for u, v in zip(trace, trace[1:]):
                    self.assertEqual(v.a, 1-u.a)
                    self.assertEqual((v.y, v.z), (u.y ^ u.a, u.z ^ (1-u.a)))
                    self.assertEqual(v.read, v.w ^ (v.y if u.a else v.z))
                self.assertEqual(trace[4], s)

    def test_ordinary_two_sweeps(self):
        for period in (16, 32):
            for data in ("0011", "1110", "0100", "1000"):
                s = parse(data)
                _, trace = replay(s, period, 4, backend="python")
                first = trace[1]
                self.assertEqual(first.read ^ first.w, first.y if s.a else first.z)

    def test_control_edit(self):
        for period, a, y, z in itertools.product((16, 32), (0, 1), (0, 1), (0, 1)):
            s = State(a, y, z, 1)
            q = [(period, period-8, 2)]
            _, normal = sample(s.row(period), q)
            _, changed = sample(s.row(period), q, flip=(0, control(period)))
            self.assertEqual(normal, [f"{z ^ (1-a)}{y ^ a}"])
            self.assertEqual(changed, [f"{z ^ a}{y ^ (1-a)}"])

    def test_updated_cell_edit(self):
        for period, a, w in itertools.product((16, 32), (0, 1), (0, 1)):
            s = State(a, 1, 0, w)
            t = period+s.next(period).lag(period)
            q = [(t, t-9, 1)]
            _, normal = sample(s.row(period), q)
            for j in (-7, -8):
                _, edited = sample(s.row(period), q, flip=(period, period+j))
                self.assertEqual(edited != normal, j == s.chosen)

    def test_third_target(self):
        for y, z, u in itertools.product((0, 1), repeat=3):
            s = State(1, y, z, 0)
            row = s.row(32, str(u))
            _, raw = sample(row, [(32, 22, 4), (64, 54, 2)])
            changed = 1-y
            self.assertEqual(int(raw[0][3]), changed)
            self.assertEqual([int(b) for b in raw[1]], [int(b)^changed for b in raw[0][:2]])
            _, altered = sample(row, [(64, 54, 2)], flip=(32, 25))
            self.assertEqual(altered, ["".join(str(1-int(b)) for b in raw[1])])

    def test_scan(self):
        for b in (0, 1):
            _, events = scan(b, 64)
            self.assertEqual(len(events), 127)
            self.assertEqual(events[0].ray-9, -10-b)

    def test_errors(self):
        for s in ("10", "010x", "00000"):
            with self.assertRaises(ValueError):
                parse(s)
        with self.assertRaises(ValueError):
            replay(parse("1100"), 8)
        with self.assertRaises(ValueError):
            replay(parse("1100"), rounds=0)
