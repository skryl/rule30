"""Two conditional live pickups, all physical card maps and all truth tables."""

from itertools import product
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta_toll_east.strike_grid_dual.penta_toll_east_strike_grid_dual import (
    ADDR, PHASE, accept, card, landing, occupied_packet, replay,
)


class StrikeGridDual(unittest.TestCase):
    def test_card(self):
        modes = set()
        for mask in range(16):
            mode, dest = card(mask)
            modes.add(mode)
            codes = ADDR[mode]
            self.assertEqual(dest[0], 3)
            for a, b in product(range(2), repeat=2):
                i = occupied_packet(str(a), b)
                chosen = codes.index(i) if i in codes else 3
                self.assertEqual(dest[chosen], accept(mask, a, b))
                out = landing(3+dest[chosen], "G", mask)
                self.assertEqual(out[2], PHASE[3+accept(mask, a, b)])
        self.assertEqual(modes, {"report", "high", "low"})
        with self.assertRaises(ValueError):
            card(16)

    def test_routes(self):
        for a, low, high in product(range(2), repeat=3):
            early = 3 if a else 2*low
            late = 2*high if a else 3+low
            self.assertEqual(landing(early, "A", 10)[2], PHASE[1 if a else 3+low])
            final = occupied_packet(str(a), high if a else low)
            self.assertEqual(landing(late, "L", 10)[2], PHASE[final])
        for cmd in "ALG":
            self.assertEqual(landing(1, cmd, 10), (0, 0, PHASE[0]))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_both(self):
        for gate, mask in (("01", 6), ("10", 9)):
            s = replay("1", gate=gate, mask=mask)[1]
            a = int(gate[s[1].raw])
            b = s[2+a].raw
            self.assertEqual((s[4].first, s[4].second), (a, b))
            self.assertEqual(s[4].packet, occupied_packet(str(a), b))
            self.assertEqual(s[6].pulse, not accept(mask, a, b))
            self.assertFalse(any(v.pulse for v in s[:6]))


if __name__ == "__main__":
    unittest.main()
