"""Two synchronized routes through period-17 stock change a later address."""

import unittest

from research.general.grid_revisit import grid_revisit_phase_delay_rate as rate
from research.general.grid_revisit import grid_revisit_phase_delay_read as read
from research.general.orbits.orbits import EXE
from research.hidden_tile.follow.hidden_tile_follow_pair_proof import relay
from research.hidden_tile.follow.hidden_tile_follow_phase import tick
from research.hidden_tile.overview.hidden_tile import _phase


class Plates(unittest.TestCase):
    def test_stock(self):
        clock = [_phase(0, i) % 4 for i in range(17)]
        seam = relay()[68]
        for b, ticks in enumerate((357, 374)):
            field = rate.plate(b)
            self.assertEqual(len(field), 428)
            word = p = int(field[::-1], 2)
            for pair in clock:
                self.assertEqual(p % 4, pair)
                p = tick(p | (pair << 428)) % (1 << 428)
            self.assertEqual(p, word)
            # One extension per admissible input. Lean verifies all extensions.
            for _, tail in seam:
                p = (tail << 428) | word
                for t in range(ticks):
                    self.assertEqual(p % 4, clock[t % 17])
                    p = tick(p)
                self.assertTrue(any(p % (1 << n) == q for n, q in seam))

    def test_one_pin(self):
        x = read.prepare(rate.install("00", "11", "10", {}))
        self.assertEqual(len(x.right), 1246)
        for i in (0, 1):
            y = read.prepare(rate.install(("10", "01")[i], "11", "10", {}))
            self.assertEqual(y, rate.select(x, i))
            self.assertEqual((x[rate.pin(i)], y[rate.pin(i)]), (0, 1))
        with self.assertRaises(ValueError):
            rate.select(x, 2)
        with self.assertRaises(ValueError):
            rate.install("0", "00", "00", {})


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class Orbit(unittest.TestCase):
    def test_address(self):
        entries = {36: "1N", 37: "01"}
        first = rate.replay("00", "01", "00", entries, request=1, count=2)
        second = rate.replay("00", "01", "10", entries, request=1, count=2)
        self.assertEqual((first.first_tick, first.readings), (359274, ("10", "01")))
        self.assertEqual((second.first_tick, second.readings), (369240, ("01", "00")))

    def test_disabled(self):
        self.assertIsNone(rate.replay("1", "0", "1", {}).first_tick)


if __name__ == "__main__":
    unittest.main()
