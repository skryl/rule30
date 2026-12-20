"""Physical contacts, arithmetic and a fresh operand under causal control."""

import unittest

from research.general.grid_revisit import grid_revisit_clock_rail_cross as cross
from research.general.orbits.orbits import EXE


class Cross(unittest.TestCase):
    def test_reference(self):
        _, record = cross.observe(1, (cross.Reload(0, 0),), backend="python")
        self.assertEqual(record, cross.Reading((1, 0), (1,)))

    def test_common_stock_and_dates(self):
        ops = ("+", "-", cross.Reload(2, 1), "-", cross.Reload(1, 0), ".")
        stock = []
        for j in (0, 1, 2):
            row = cross.initial(j, ops)
            cuts = cross.boundaries(j, ops)
            self.assertEqual(len(row.data), cuts[-1].port)
            stock.append(row.data[:-cuts[0].port])
            dates = [cut.physical(cmd) for cmd, cut in zip(ops, cuts)]
            self.assertTrue(all(a[0] < b[0] for a, b in zip(dates, dates[1:])))
            for cmd, cut, (t, site) in zip(ops, cuts, dates):
                self.assertEqual(t-site, cut.probe(cmd)[1])
        self.assertEqual(len(set(stock)), 1)

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_control_and_override(self):
        ops = ("+", "-", cross.Reload(2, 1), "-", cross.Reload(1, 0), ".")
        for j, counts in [(0, (0, 1, 0, 3, 2, 0, 0)), (1, (1, 2, 1, 1, 0, 1, 1))]:
            _, live = cross.observe(j, ops)
            self.assertEqual(live.counts, counts)
            self.assertEqual(live.contacts, tuple(int(v > 0) for v in counts[:-1]))
            for v, expected in [(0, (3, 2, 0, 0)), (1, (1, 0, 1, 1))]:
                _, changed = cross.observe(j, ops, force=(2, v))
                self.assertEqual(changed.counts, expected)
                self.assertEqual(changed.contacts, tuple(int(k > 0) for k in expected[:-1]))

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_arithmetic_and_reset(self):
        ops = (".", "+", "+", "-", "-", "-", cross.Reload(3, 0), ".")
        for j in (1, 2):
            _, live = cross.observe(j, ops)
            final = 3 if j == 1 else 0
            self.assertEqual(live.counts, (j, j, j+1, j+2, j+1, j, j-1, final, final))

    def test_errors(self):
        with self.assertRaises(ValueError):
            cross.Reload(-1, 0)
        with self.assertRaises(ValueError):
            cross.initial(-1, ())
        with self.assertRaises(ValueError):
            cross.observe(1, ("?",))
        with self.assertRaises(ValueError):
            cross.observe(1, (".",), force=(0, 1))


if __name__ == "__main__":
    unittest.main()
