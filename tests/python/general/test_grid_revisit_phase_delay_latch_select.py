"""A single literal cell in a requested record selects an address 3060 ticks later."""

import unittest

from research.general.grid_revisit import grid_revisit_phase_delay_latch_select as select
from research.general.orbits.orbits import EXE


class Layout(unittest.TestCase):
    def test_independent_pins(self):
        a = select.source("010", "000")
        b = select.source("010", "101")
        self.assertEqual(len(a), 764+7020*3)
        self.assertEqual([i for i, (x, y) in enumerate(zip(a, b)) if x != y], [945, 14985])
        self.assertEqual(select.source("0100", "0000"), a+select.east())
        with self.assertRaises(ValueError):
            select.source("0", "01")


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class Timing(unittest.TestCase):
    def test_first(self):
        for q in ("1", "0110", "00001"):
            for d in ("0", "1"):
                k = q.index("1")
                for filler in ("0", "1"):
                    w = filler*k+d+filler*(len(q)-1-k)
                    self.assertEqual(select.replay(q, w)[1:],
                                     (742+3060*(2*k+int(d == "0")), "01001100001100011101"))

    def test_quiet(self):
        self.assertEqual(select.replay("0000", "1011")[1:], (None, None))


if __name__ == "__main__":
    unittest.main()
