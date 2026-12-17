"""One unphased block, with all unspecified samples free."""

import os
from random import Random
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_home.hidden_tile_holly_home import stock
from research.general.orbits.orbits import EXE
from research.tag_relay.dial.tag_relay_dial import PERIOD, LOWS, HIGHS, matches, scan
from research.tag_relay.stock.tag_relay_stock import assemble, observe, table
from research.tag_relay.veto_fixed.tag_relay_veto_fixed import DELAY, replay, seed


def arbitrary(random, flag):
    """Vary everything outside the protected interval and the blank."""
    w = list(format(random.getrandbits(PERIOD), f"0{PERIOD}b"))
    w[902] = "0"
    w[965:53083] = [str(stock(13+10*u)) for u in range(52118)]
    w[1291] = str(int(not flag))
    return "".join(w)


class Clock(unittest.TestCase):
    def test_rotations(self):
        r = Random(730)
        for flag in (False, True):
            w = arbitrary(r, flag)
            for start in (0, 1, 902, 903, 1291, 1292, 51500, 56000, PERIOD-1,
                          *(r.randrange(PERIOD) for _ in range(20))):
                raw = w[start:]+w[:start]
                self.assertEqual(matches(raw), 1 << ((902-start) % PERIOD))
                self.assertEqual(scan(raw), (start, flag))

    def test_mask(self):
        self.assertEqual(len(LOWS)+len(HIGHS), 178)
        rng = Random(903)
        w = arbitrary(rng, True)
        for site in LOWS+HIGHS:
            pos = site+902
            raw = w[:pos]+str(1-int(w[pos]))+w[pos+1:]
            self.assertFalse(matches(raw) >> 902 & 1)
        self.assertIsNone(scan("0"*PERIOD))
        with self.assertRaises(ValueError):
            scan(w[:-1])

    def test_short_collision(self):
        w = arbitrary(Random(4), False)
        v = arbitrary(Random(4), True)
        self.assertEqual(w[1292:]+w[:1291], v[1292:]+v[:1291])
        self.assertNotEqual(scan(w), scan(v))


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "requires orbit_fast and preload_fast")
class Raw(unittest.TestCase):
    def test_changes(self):
        cards = (table((4,)*8), table((2,)*8))
        col = observe(assemble(cards, 6, full=False), 2, ()).sensor
        for z in (0, 1291, 1292, 45000, PERIOD, PERIOD+1291, PERIOD+1292, 2*PERIOD+902):
            self.assertEqual(scan(col[z:z+PERIOD]), (z % PERIOD, 1291 < z <= PERIOD+1291))

    @unittest.skipUnless(os.getenv("TAG_DIAL_FULL"), "set TAG_DIAL_FULL=1 for a C6 column")
    def test_veto(self):
        col = replay(seed("01"), 3, flip=32).sensor
        for k in range(34):
            for u in (-78, 0, 902, 1291, 1292, 53180):
                z = DELAY+PERIOD*k+u
                if z <= DELAY+33*PERIOD+902:
                    self.assertEqual(scan(col[z:z+PERIOD]), (u % PERIOD, 30 <= k+(u>1291) < 33))


if __name__ == "__main__":
    unittest.main()
