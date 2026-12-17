import unittest

from research.compass_growth.counter_race_select.compass_growth_counter_race_select import MACHINE, clock, deadline, encode, replay, wire
from research.general.orbits.orbits import EXE
from research.two_ray.overview.two_ray import State, validate


class TestSelect(unittest.TestCase):
    def test_split(self):
        lo = -200
        a, b, c = (encode(x, y, 0, lo=lo) for x, y in ((1, 1), (1, 2), (2, 1)))
        self.assertEqual(a.data[:-lo], b.data[:-lo])
        self.assertEqual(a.data[-lo:], c.data[-lo:])
        d = encode(1, 1, 1, lo=lo)
        self.assertEqual(a.data[:-1], d.data[:-1])
        self.assertEqual(a.data[-1]+d.data[-1], "01")
        self.assertEqual(a.start+len(a.data)-1, 13+105*clock(1))

    def test_ordinary(self):
        validate(MACHINE, State(0, 0, 0))
        self.assertEqual(len(MACHINE), 23)
        for x, y in ((0, 0), (1, 1), (1, 2), (2, 1), (2, 2), (0, 1)):
            for b in range(2):
                r = replay(x, y, b, backend="python")
                self.assertEqual(r.events[0].state, State(b, x, y))
                self.assertTrue(all(e.state.step(MACHINE) == e.result for e in r.events))
                expected = deadline(y) if y <= x and b == y % 2 else None
                self.assertEqual(expected, r.first)
                if expected is not None:
                    self.assertEqual(r.events[-1].result, State(6, x-y, 0))
                elif y <= x:
                    self.assertEqual(r.events[-1].result, State(7, x-y+1, 0))
                else:
                    self.assertEqual(r.events[-1].result, State(19, 0, y-x))

    def test_terminal(self):
        a, b = replay(1, 1, 0), replay(1, 1, 0, flip=True)
        self.assertIsNone(a.first)
        self.assertEqual((b.edit, b.first), ((52, 5421), 10894))
        self.assertEqual(a.events[:2], b.events[:2])
        self.assertEqual(a.events[2].state, b.events[2].state)
        self.assertEqual((a.events[2].result.pc, b.events[2].result.pc), (4, 6))

    def test_each_selector(self):
        for x, y in ((2, 2), (1, 2)):
            for b in range(2):
                natural = replay(x, y, b)
                for i in range(min(x, y)+1):
                    r = replay(x, y, b, at=i)
                    self.assertEqual(r.edit, (clock(i), wire(y, i)))
                    self.assertEqual(r.events[:2*i], natural.events[:2*i])
                    self.assertEqual(r.events[2*i].value ^ natural.events[2*i].value, 1)
                    self.assertEqual(r.first, deadline(y) if y <= x and b != y % 2 else None)

    def test_growth(self):
        first = replay(0, 0, 1, 1, "python")
        second = replay(0, 1, 1, 1, "python")
        self.assertEqual(first.events[-1].result, State(19, 0, 1))
        self.assertEqual(second.events[-1].result, State(7, 3, 0))
        self.assertIsNone(first.first)
        self.assertIsNone(second.first)

    def test_args(self):
        with self.assertRaises(ValueError):
            replay(0, 1, 0, flip=True)
        with self.assertRaises(ValueError):
            replay(1, 1, 1, at=2)
        with self.assertRaises(ValueError):
            replay(0, 0, 2)

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        a = replay(1, 1, 0, backend="python", at=0)
        b = replay(1, 1, 0, backend="scalar", at=0)
        self.assertEqual((a.events, a.first), (b.events, b.first))
