import unittest

from research.compass_growth.counter_twin.compass_growth_counter_twin import layout, scan, sense, swapped, unpack, valuation
from research.general.orbits.orbits import EXE


class TestSealTwin(unittest.TestCase):
    def test_unordered_pair_and_current_date(self):
        for high in range(9):
            for low in range(min(high, 1)+1):
                a, b = layout(high, low), layout(low, high)
                self.assertEqual(a.start+high-low, b.start)
                self.assertEqual((a.phase, a.key, a.station), (b.phase, b.key, b.station))
                self.assertEqual(a.arrival, b.arrival)
                self.assertEqual(a.pos(0), b.pos(0))
                for t in (0, 1, a.tick//2, a.tick-1, a.tick, a.tick+1):
                    self.assertEqual(a.pos(t), b.pos(t))
                    self.assertEqual(unpack(a.pos(t)), (high, low, t))

    def test_common_calendar_opposite_decisions(self):
        for high, low in ((1, 0), (2, 0), (3, 1), (5, 1), (8, 0), (8, 1)):
            with self.subTest(high=high, low=low):
                a, b = swapped(high, low, "python")
                self.assertEqual((a.first, b.first), (26, None))
                self.assertEqual((a.reversed_x, b.reversed_x), (None, 26))
                self.assertEqual((a.reversed_y, b.reversed_y), (None, 26))
                self.assertEqual(a.visits[-1].right, b.visits[-1].right)
                self.assertNotEqual(a.visits[1].tick, b.visits[1].tick)
                for r in (a, b):
                    for g in r.visits:
                        self.assertEqual(scan(g.right, g.post), (g.read, g.rest))
                        age, d = sense(g.right, g.post)
                        self.assertEqual(age, r.layout.start+g.tick)
                        self.assertLess(d, -g.read.gate.port)
                        flipped = str(1-g.read.gate.bit)+g.post[1:]
                        self.assertEqual(sense(g.right, flipped), (age, d))
                        probe = len(g.post)-1-d
                        other = g.post[:probe]+str(1-int(g.post[probe]))+g.post[probe+1:]
                        self.assertEqual(abs(sense(g.right, other)[0]-age), high-low)

    def test_equal_inputs_and_invalid_probes(self):
        for n in (0, 1):
            a, b = swapped(n, n, "python")
            self.assertEqual(a, b)
            self.assertIsNone(a.first)
        with self.assertRaises(ValueError):
            valuation(-1)
        with self.assertRaises(ValueError):
            unpack(0)
        with self.assertRaises(ValueError):
            sense(layout(8, 0).pos(1), "1")

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        self.assertEqual(swapped(2, 1), swapped(2, 1, "python"))
