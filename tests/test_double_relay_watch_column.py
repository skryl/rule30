import unittest

from research.double_relay.watch.double_relay_watch import Layout, State
from research.double_relay.watch_column.double_relay_watch_column import Geometry, index, install, replay
from research.general.orbits.orbits import sample


class ColumnTests(unittest.TestCase):
    def test_shortest_phase(self):
        for t in range(5000):
            n = index(t)
            self.assertEqual((n+3*t) % 11, 10)
            self.assertGreaterEqual(36+39*n, 26*t+140)
            # The next smaller phase would violate the necessary bound.
            self.assertLess(36+39*(n-11), 26*t+6)

    def test_dummy_and_direct_compilers(self):
        for x, y in ((0, 2), (1, 0), (5, 18), (255, 23), (1 << 30, 45)):
            m = install(x, y)
            self.assertEqual(m, install(x, y, dummy=True))
            g, row = m
            self.assertEqual(row.start, 9)
            self.assertEqual(len(row.left), 143)
            self.assertLessEqual(3*len(row.data), 23*y+365*g.width+479)
            self.assertLessEqual(3*g.date(y), 55*g.age+939)
            self.assertEqual(row.data[-2:], "01")

    def test_translated_upper_region(self):
        for x, y in ((0, 1), (2, 5), (41, 9)):
            g, row = install(x, y)
            earlier = Layout(g.width, g.capacity).clock(x, y)
            cut = g.pin-g.time(y)
            shift = earlier.station-g.site
            for i in range(cut, g.site+2):
                self.assertEqual(row[i], earlier.row[i+shift])

    def test_source_and_exact_detectors(self):
        for x, y in ((0, 0), (0, 2), (0, 3), (0, 17), (9, 44), (1 << 12, 39)):
            g, row = machine = install(x, y)
            z = replay(machine)
            self.assertTrue(z.column.startswith("01"))
            for i in range(y+1):
                self.assertEqual(z.states[i], State("second" if i % 2 else "first", x, y-i))
            q = int(y % 2 == 0)
            self.assertEqual(z.states[-1], State("test" if q else "spin", x, 0))
            self.assertEqual(z.outcome, State("halt" if q and x == 0 else "spin", max(0, x-q), 0))
            self.assertEqual(z.enable, q)
            self.assertEqual(z.terminal, int(q and x == 0))
            self.assertEqual(z.temporal, z.date if z.terminal else None)
            self.assertEqual(z.spatial, z.temporal)
            self.assertEqual(row[g.site-y], 1)

    def test_three_edits_preserve_history(self):
        for x, y in ((0, 3), (0, 8), (1, 5), (1, 2), (6, 4)):
            m = install(x, y)
            z = replay(m)
            for edit, active in (("pc", not z.enable and x == 0),
                                 ("sign", x == 1 or x == 0 and not z.enable),
                                 ("pin", not z.terminal)):
                v = replay(m, edit=edit)
                t, _ = v.edit
                self.assertEqual(v.column[:t+1], z.column[:t+1])
                self.assertEqual(v.temporal, z.date if active else None)
                self.assertEqual(v.terminal, int(active))
                if edit == "pc":
                    self.assertEqual(v.states[:y], z.states[:y])
                    self.assertEqual({v.states[y], z.states[y]},
                                     {State("first", x, 0), State("second", x, 0)})
                if edit == "sign":
                    self.assertEqual(v.digits[0].closing, z.digits[0].closing)
                    self.assertNotEqual(v.digits[0].sent, z.digits[0].sent)

    def test_fixed_geometry(self):
        g = Geometry(4, 26)
        for x in (0, 13):
            for y in (0, 1, 4, 11, 24, 25):
                m = install(x, y, g)
                self.assertEqual(m, install(x, y, g, dummy=True))
                z = replay(m)
                self.assertEqual(z.temporal, g.date(y) if x == 0 and y % 2 == 0 else None)
                self.assertEqual(z.digits[0].site, g.site-7)

    def test_every_column_sample_independently(self):
        m = install(0, 2)
        z = replay(m)
        self.assertEqual((len(m.row.data), z.temporal), (249, 511))
        _, samples = sample(m.row, [(i, 2, 1) for i in range(len(z.column))], "python")
        self.assertEqual("".join(samples), z.column)
        edited = replay(m, edit="pc")
        _, samples = sample(m.row, [(i, 2, 1) for i in range(len(z.column))],
                            "python", flip=edited.edit)
        self.assertEqual("".join(samples), edited.column)

    def test_invalid(self):
        for x, y in ((-1, 1), (0, -1), (2, 0), (0, 2)):
            with self.assertRaises(ValueError):
                install(x, y, Geometry(1, 2))
        with self.assertRaises(ValueError):
            replay(install(0, 2), edit="unknown")


if __name__ == "__main__":
    unittest.main()
