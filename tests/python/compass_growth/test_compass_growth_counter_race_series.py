import unittest
from itertools import product

from research.compass_growth.counter_race.compass_growth_counter_race import replay as plain
from research.compass_growth.counter_race_series.compass_growth_counter_race_series import compile_table, cropped, encode, fee, replay
from research.general.orbits.orbits import EXE
from research.two_ray.overview.two_ray import State


class TestSeries(unittest.TestCase):
    def test_empty(self):
        for x, y in ((0, 0), (1, 0), (0, 2), (1, 1)):
            a, b = replay([], x, y, 0, "python"), plain(x, y, 0, "python")
            self.assertEqual((a.events, a.first, a.through), (b.events, b.first, b.through))

    def test_backwards_clipping(self):
        for ns in ([], [0]):
            x, y = 1, 1
            a, b = compile_table(ns).fields(x, y)
            full = encode(ns, x, y)
            for width in (0, 1, 7, 8, 21, 113):
                lo = -44-286*a-width
                self.assertEqual(cropped(a, b, lo).data, full.data[lo-full.start:])
            self.assertEqual(replay(ns, x, y, full=True), replay(ns, x, y))

    def test_instruction_dates(self):
        for ns in ([0], [1], [0, 1], [2, 0], [1, 0, 1]):
            d = compile_table(ns)
            self.assertEqual(len(d.table), 20+2*len(ns)+sum(ns))
            for x, y in product(range(2), range(4)):
                r = replay(ns, x, y, backend="python")
                self.assertEqual(r.events[0].state, State(d.entry, x, y))
                self.assertTrue(all(e.state.step(d.table) == e.result for e in r.events))
                self.assertTrue(all(a.tick < b.tick for a, b in zip(r.events, r.events[1:])))
                expected = 286*d.fields(x, y)[1]+26 if y <= x+sum(ns) else None
                self.assertEqual(r.first, expected)
                for j, n in enumerate(ns):
                    used = x+sum(ns[:j])
                    if used > y:
                        self.assertEqual(len(r.handoffs), j)
                        break
                    v = r.handoffs[j]
                    self.assertEqual(v.tick, 286*(sum(map(fee, ns[:j+1]))+d.stride*used))
                    self.assertEqual(v.instructions, 2*used+j+1+sum(ns[:j+1]))
                    self.assertEqual((v.state.x, v.state.y), (n, y-used))
                else:
                    self.assertEqual(len(r.handoffs), len(ns))

    def test_two_positive_refills(self):
        a = replay([2, 1], 1, 4, backend="python")
        b = replay([2, 1], 1, 5, backend="python")
        self.assertEqual(a.first, 4030)
        self.assertEqual(a.events[-1].result, State(3, 0, 0))
        self.assertEqual([r.tick for r in b.handoffs], [1144, 3146])
        self.assertEqual([r.state[1:] for r in b.handoffs], [(2, 4), (1, 2)])
        self.assertIsNone(b.first)
        self.assertEqual(b.events[-1].result, State(16, 0, 1))

    def test_growth(self):
        r = replay([0, 1], 1, 3, 1, "python")
        self.assertEqual(r.events[-1].result, State(4, 3, 0))
        self.assertIsNone(r.first)

    def test_budget(self):
        self.assertEqual([fee(n) for n in (0, 285, 286, 571, 572)], [1, 1, 2, 2, 3])
        with self.assertRaises(ValueError):
            replay([-1], 0, 0)
        with self.assertRaises(ValueError):
            replay([2], -1, 0)
        with self.assertRaises(ValueError):
            replay([2], 1, 1, -1)

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        a, b = replay([1, 2], 1, 4, backend="scalar"), replay([1, 2], 1, 4, backend="python")
        self.assertEqual((a.events, a.handoffs, a.first), (b.events, b.handoffs, b.first))
