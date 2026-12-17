"""Exact tapes, varying multiplicities and the 14-tick autonomous continuation."""

from itertools import product
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo import PERIOD, UNIT
from research.penta_toll_east.strike_grid_growth.penta_toll_east_strike_grid_growth import (
    MOTIF, check, instructions, raw_slot, read_field, replay,
)


class StrikeGridGrowth(unittest.TestCase):
    def test_silent_carrier(self):
        for t in range(14):
            self.assertFalse(all(read_field(-881, t+82+505*i) for i in range(8)))
            for j in range(-740, -1):
                w, c, e = (read_field(i, t) for i in (j-1, j, j+1))
                self.assertEqual(read_field(j, t+1), w ^ (c | e))
            for j in range(-740, -9):
                self.assertEqual(read_field(j, t), read_field(j-728, t))
        self.assertEqual("".join(str(read_field(-16, UNIT*i)) for i in range(7)),
                         MOTIF[1:]+MOTIF[:1])

    def test_all_prefixes(self):
        for n in range(9):
            slots = 7*(n//7+1)
            for digits in product("01", repeat=n):
                word = "".join(digits)
                self.assertEqual(instructions("0"+word), instructions("1"+word))
                for weights in ((1,), (3, 1, 2)):
                    trace, reports = check(word, n+36, weights)
                    if "1" not in word[::2]:
                        self.assertEqual(len(trace), n)
                        self.assertEqual(reports, tuple(UNIT*k+PERIOD for k in range(n, slots)))
                        continue
                    self.assertFalse(reports)
                    self.assertEqual(trace[n+1].slot, slots)
                    self.assertEqual("".join(b.head for b in trace[n:n+35]), MOTIF*5)
                    self.assertGreaterEqual(trace[-1].length, 42)
                    self.assertEqual(raw_slot(n, n+1)-raw_slot(n, n), slots-n)
                    if weights == (1,):
                        self.assertEqual(trace[-1].length, trace[n].length+35)

    def test_rejected_inputs(self):
        for weights in ((), (1, 0), (-1,)):
            with self.assertRaises(ValueError):
                check("1", weights=weights)
        with self.assertRaises(ValueError):
            check("2")

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_physical_handoff(self):
        _, trace, reports = replay("1", 37)
        self.assertEqual(trace[-1].length, 42)
        self.assertFalse(reports)


if __name__ == "__main__":
    unittest.main()
