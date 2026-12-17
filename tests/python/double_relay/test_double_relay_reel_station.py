"""A common three-site station and a continuous physical alarm column."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.reel_feed.double_relay_reel_feed import SITES, code, update
from research.double_relay.reel_station.double_relay_reel_station import (ANCHOR, DOWN, MIDDLE, PERIOD, PHASE,
                                       SENSOR, START, UP, arm, replay, seed, west)
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import SPATIAL, VERTICAL
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import ARRIVE, packet
from research.general.orbits.orbits import EXE
from research.general.packets.relay import evolve

WORDS = tuple(f"{i:03b}" for i in range(8))


class Local(unittest.TestCase):
    def test_tables(self):
        self.assertEqual((len(SPATIAL), len(VERTICAL)), (4580, 4096))
        self.assertEqual(SENSOR-START, 4095)
        for m, phase in PHASE.items():
            t, w, q = UP
            s = packet(phase)
            for r in range(256):
                x = q | (m << w) | (r << (w+4))
                self.assertEqual(evolve(x, t) % (1 << len(s)), int(s[::-1], 2))
            t, w, q = DOWN
            y = q | (int(packet(ARRIVE[phase])[::-1], 2) << w)
            self.assertEqual(evolve(y, t) % 16, m)

    def test_bad_parameters(self):
        for f in (lambda: arm(-1), lambda: arm(2, 0), lambda: replay("000", ""),
                  lambda: replay("111", "1", edit=(1, "A")),
                  lambda: replay("111", "0", edit=(0, "D"))):
            self.assertRaises(ValueError, f)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(),
                     "build orbit_fast and preload_fast to sample the full stations")
class Physical(unittest.TestCase):
    def test_common_west(self):
        for h in "01":
            self.assertEqual(west(h+"10")[-PERIOD:], west(h))
            rows = [seed(w, h) for w in WORDS]
            self.assertEqual({j for j in range(-PERIOD, 11)
                              if len({r[j] for r in rows}) > 1}, {3, 4, 7})
        self.assertNotEqual(west("0"), west("1"))

    def test_all_starts(self):
        for w in WORDS:
            r = replay(w, "10", right="011" if int(w[1]) else "1")
            v, b = r.visits
            target = update(w, 1)
            self.assertEqual((v.actual, v.result, b.actual), (w, target, target))
            self.assertEqual(v.middle, MIDDLE[target[:2]])
            self.assertEqual(v.contact, int((w[0] == w[1] == "1") if w[2] == "1"
                                            else w[0] == "0"))
            self.assertEqual(v.contact, int(ANCHOR in r.alarm))
            self.assertEqual(len(r.column), 2*PERIOD)

    def test_all_generated_inputs(self):
        s = arm(1, 3)
        raw = replay("100", s, right="1101")
        self.assertEqual(raw.alarm, tuple(k*PERIOD+ANCHOR for k in (3, 4, 5)))
        self.assertEqual(raw.visits[3].actual, "111")
        self.assertEqual(raw.visits[3].result, "010")
        for j in SITES:
            y = replay("100", s, right="1101", edit=(3, j))
            self.assertEqual(y.visits[:3], raw.visits[:3])
            self.assertEqual(y.column[:3*PERIOD+851], raw.column[:3*PERIOD+851])
            self.assertEqual(code(y.visits[3].operand) ^ code("111"), 1 << SITES[j])
            self.assertEqual(y.alarm, ())
            self.assertTrue(all(v.result[0] == "1" for v in y.visits))


if __name__ == "__main__":
    unittest.main()
