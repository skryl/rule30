import unittest
from unittest.mock import patch

from research.compass_growth.counter_race_dual import compass_growth_counter_race_dual as dual
from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.compass_growth.counter_stop.compass_growth_counter_stop import LEFT
from research.general.orbits.orbits import EXE
from research.two_ray.overview.two_ray import State, validate


class TestDual(unittest.TestCase):
    def test_launch(self):
        t = dual.closing(0)
        a = dual.encode(0, 0, 0)
        self.assertEqual((a.start, a.left, a.right), (dual.offset(0), LEFT, "0"))
        b = dual.encode(0, 1, 1)
        self.assertEqual(a.data[:-a.start], b.data[:-b.start])
        self.assertEqual(dual.encode(0, 0, 1).data, a.data[:-1]+"1")
        for x in range(3):
            r = 13-dual.closing(x)
            c = dual.encode(x, 0, 0, lo=r-87)
            self.assertEqual(c[r], 0)
            self.assertEqual(c.data[-c.start:], a.data[-a.start:])
            self.assertTrue(all(c[j] == bit(12+j) for j in range(r+1, 0)))
        self.assertEqual(dual.encode(0, 0, 0, lo=-t-48).data, a.data[-t-48-a.start:])
        self.assertEqual(dual.replay(0, 0, 1), dual.replay(0, 0, 1, full=True))

    def test_inverse(self):
        for t in (1, 2, 4, 9, 15, 16, 17, 104):
            r = 13-t
            width = 58
            lower = dual.inverse(t, width)
            row = [int(v) for v in lower]+[0]+[bit(12+r+k) for k in range(1, 2*t+1)]
            for _ in range(t):
                row = [a ^ (b | c) for a, b, c in zip(row, row[1:], row[2:])]
            self.assertEqual(row[:-1], [bit(25-j) if j > 7 else (48 >> (7-j)) & 1
                                       for j in range(width, 0, -1)])

    def test_unedited(self):
        validate(dual.MACHINE, State(2, 0, 0))
        self.assertEqual(len(dual.MACHINE), 84)
        for x, y in ((0, 0), (1, 0), (1, 1), (0, 1), (1, 2), (2, 1), (2, 2)):
            for b in range(2):
                r = dual.replay(x, y, b, backend="python")
                self.assertTrue(all(e.state.step(dual.MACHINE) == e.result for e in r.events))
                self.assertEqual(r.edits, ())
                early = y <= x and b == y % 2
                self.assertEqual(r.selector, (b ^ (y % 2)) if y <= x else None)
                late = x % 12 in (1, 2, 3, 5, 7, 10)
                want = dual.deadline(y) if early else dual.closing(x)+26 if late else None
                self.assertEqual(r.first, want)

    def test_longer_drain(self):
        r = dual.replay(2, 0, 1)
        self.assertEqual([e.pins for e in r.events[1:]], ["11010", "11010", "01110"])
        self.assertEqual([e.written for e in r.events[1:]], ["001", "001", "100"])
        self.assertEqual([e.state.x for e in r.events[1:]], [2, 1, 0])
        self.assertEqual(r.first, 18473)

    def test_same_seed_two_edits(self):
        with patch.object(dual, "encode", wraps=dual.encode) as make:
            early = dual.replay(2, 1, 1)
            late = dual.replay(2, 1, 1, flip_y=True)
            never = dual.replay(2, 1, 1, flip_y=True, flip_x=True)
            self.assertEqual(len(make.call_args_list), 3)
            self.assertTrue(all(c == make.call_args_list[0] for c in make.call_args_list))
        self.assertEqual((early.first, late.first, never.first), (9222, 18473, None))
        self.assertEqual(never.edits, ((44, 4589), (18446, 12)))
        self.assertEqual(early.events[:2], late.events[:2])
        self.assertEqual(late.events[:-1], never.events[:4])
        self.assertEqual(late.events[-1].state, never.events[4].state)
        self.assertEqual((late.events[-1].written, never.events[4].written), ("100", "101"))
        self.assertEqual([e.tick for e in never.events if e.altered], [9221, 18446])

    def test_causal_and_growth(self):
        s = dual.replay(0, 0, 1, 1, "python")
        t = dual.replay(0, 1, 1, 1, "python")
        self.assertEqual(s.events[-1].result, State(dual.GROW+12, 0, 1))
        self.assertEqual(t.events[-1].result, State(dual.GROW, 3, 0))
        for y in (0, 1):
            self.assertEqual(dual.replay(0, y, 1, flip_x=True).first, 4679)
        self.assertEqual(dual.replay(0, 0, 0, flip_y=True, flip_x=True).first, 4679)

    def test_invalid(self):
        for args in ((-1, 1, 1), (1, -1, 1), (0, 0, 2)):
            with self.assertRaises(ValueError):
                dual.replay(*args)
        with self.assertRaises(ValueError):
            dual.replay(1, 0, 0, flip_x=True)
        with self.assertRaises(ValueError):
            dual.replay(0, 1, 1, flip_y=True)

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        s = dual.replay(1, 1, 1, 1, "python", flip_y=True, flip_x=True)
        t = dual.replay(1, 1, 1, 1, "scalar", flip_y=True, flip_x=True)
        self.assertEqual((s.events, s.first, s.edits), (t.events, t.first, t.edits))
