"""Finite-state schedules compared with independent absolute positions."""

from itertools import product
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tandem import (
    View, cycle, plan, trial,
)


class TestTandem(TestCase):
    def check_path(self, g, lines, initial, steps):
        d = len(lines)
        cells, pairs = plan(g, lines, initial, steps)
        self.assertEqual(trial(g, d, cells.pop, steps), pairs)
        self.assertFalse(cells)
        i = initial
        for pair in pairs[1:]:
            q, r = divmod(i, d)
            if lines[r] is None:
                self.assertIsNone(pair)
                break
            a, b = lines[r]
            i = a*q+b
            x, y = pair
            self.assertEqual(x.time, y.time)
            self.assertEqual(x.rays-y.rays, 181116*g*d*(i//cycle(g)))
        return pairs

    def test_repeated(self):
        for g, lines in [
            (5, ((3, 1),)), (6, ((4, 1), None)),
            (10, (None, (6, 4))), (8, ((4, 2), (4, 3))),
            (25, ((5, 6), (6, 7), (7, 8))),
        ]:
            for i in range(6):
                self.check_path(g, lines, i, 4)

    def test_separated(self):
        pairs = self.check_path(5, ((3, 1),), cycle(5)+1, 2)
        self.assertTrue(all(x != y for x, y in pairs[1:]))
        self.check_path(8, ((4, 2), (4, 3)), cycle(8)-1, 1)

    def test_periods(self):
        for g, d in [(5, 1), (25, 3), (1191078146, 4314)]:
            period = cycle(g)
            for a, c, t in product((d+2, g-2), (1, g-1),
                                   (0, period-1, period, d*period-1, 10**25)):
                def gear(x):
                    return x//period+(a*x+c)//(d*period)

                def control(x):
                    return gear(x+1)-gear(x), (a*x+c)//d % period

                self.assertEqual(control(t), control(t+d*period))
                self.assertIn(control(t)[0], range(3))

    def test_halt(self):
        pairs = self.check_path(6, ((4, 1), None), 0, 10)
        self.assertIsNone(pairs[-1])
        self.assertEqual(len(pairs), 3)
        self.assertEqual(pairs[0], (View(0, 0), View(0, 0)))


if __name__ == "__main__":
    main()
