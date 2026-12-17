import unittest
from itertools import product

from research.compass_growth.counter_race_cancel.compass_growth_counter_race_cancel import GROW, MACHINE, encode, meet, receiver, replay, wake_tick
from research.compass_growth.counter_stop.compass_growth_counter_stop import LEFT
from research.general.orbits.orbits import EXE
from research.two_ray.overview.two_ray import State, validate


class TestCancellation(unittest.TestCase):
    def test_split(self):
        a, b, c = encode(1, 1), encode(1, 0), encode(0, 1)
        self.assertEqual(a.left, LEFT)
        self.assertEqual(a.data[:-a.start], b.data[:-b.start])
        self.assertEqual(a.data[-a.start:], c.data[-c.start:])
        self.assertEqual(a.right, "0")

    def test_ordinary(self):
        self.assertEqual(len(MACHINE), 21)
        validate(MACHINE, State(0, 0, 0))
        for x, y in product(range(4), repeat=2):
            r = replay(x, y, backend="python")
            self.assertEqual(r.events[0].state, State(0, x, y))
            self.assertTrue(all(e.state.step(MACHINE) == e.result for e in r.events))
            self.assertEqual(len(r.events), 2*(min(x, y)+1)+(x == y))
            expected = None if x == y else meet(min(x, y))+(23 if y < x else 34)
            self.assertEqual(r.first, expected)
            self.assertEqual(r.events[-2-(x == y)].pins, "00"+str(int(y <= x)))
            self.assertEqual(r.events[-1-(x == y)].pins, str(int(x <= y))+"00")

    def test_truth_table(self):
        for i in range(3):
            self.assertEqual(receiver(3, 4, i, "python"),
                             {"00": None, "01": 23, "10": 34, "11": None})
        with self.assertRaises(ValueError):
            receiver(1, 2, 1)

    def test_contact(self):
        for x in range(3):
            t = meet(x)
            self.assertEqual(replay(x, x, remove_x=True).first, t+23)
            self.assertEqual(replay(x, x+1, remove_x=True).first, t+286+23)
            self.assertEqual(replay(x, x+1).first, t+34)
            self.assertIsNone(replay(x, x+1, add_y=True).first)
            self.assertIsNone(replay(x, x).first)

    def test_recurrence(self):
        for m in (0, 1, 17, 99):
            r = replay(2, 2, release=m)
            self.assertEqual(r.markers, m+1)
            self.assertEqual(r.edit, (meet(2)+7+11*m, 8))
            self.assertEqual(r.first, r.edit[0]+16)

    def test_later_launch(self):
        for d in (0, 1, 85, 1000):
            a, b = encode(0, 0), encode(0, 0, d)
            delta = [j for j in range(b.start, 159) if a[j] != b[j]]
            self.assertEqual(delta, [-2-wake_tick(0, d)])
            r = replay(0, 0, wake=d)
            self.assertIsNone(r.edit)
            self.assertEqual(r.markers, d+1)
            self.assertEqual(r.first, wake_tick(0, d))
            self.assertEqual(replay(0, 1, wake=d).first, meet(0)+34)
            self.assertEqual(replay(1, 0, wake=d).first, meet(0)+23)

    def test_growth(self):
        r = replay(2, 2, legs=2, backend="python")
        self.assertIsNone(r.first)
        self.assertGreater(r.markers, 100)
        self.assertEqual(r.events[-1].result, State(GROW, 3, 0))

    def test_invalid(self):
        for opts in ({"release": 0}, {"wake": -1}, {"add_y": True, "wake": 1}):
            with self.assertRaises(ValueError):
                replay(0, 1, **opts)
        with self.assertRaises(ValueError):
            replay(4, 0, remove_x=True)

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        for opts in ({"release": 4}, {"wake": 6}, {"remove_x": True}, {"legs": 1}):
            a = replay(1, 1, backend="python", **opts)
            b = replay(1, 1, backend="scalar", **opts)
            self.assertEqual((a.events, a.first, a.markers), (b.events, b.first, b.markers))
