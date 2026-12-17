"""The same site on consecutive visits selects one alarm or no alarms."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.reel_feed.double_relay_reel_feed import code
from research.double_relay.reel_station.double_relay_reel_station import ANCHOR, PERIOD, UP, arm, replay
from research.double_relay.reel_station_wire.double_relay_reel_station_wire import counts, wire
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import packet
from research.general.orbits.orbits import EXE
from research.general.packets.relay import evolve


class Local(unittest.TestCase):
    def test_exterior(self):
        for s, width, value, phase in (("101", 4, 11, 0), ("111", 5, 19, 3)):
            for u in range(128):
                x = 95 | (code(s) << 12) | (u << 20)
                self.assertEqual(evolve(x, 11) % (1 << width), value)
            out = packet(phase)
            for u in range(64):
                y = UP[2] | (value << 23) | (u << (23+width))
                z = evolve(y, 1)
                self.assertEqual(z >> 24 & 1, int(s[1]))
                self.assertEqual(evolve(z ^ (1 << 24), 11) % (1 << len(out)), int(out[::-1], 2))

    def test_bad_turn(self):
        self.assertRaises(ValueError, wire, "111", "1", 1)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(),
                     "build orbit_fast and preload_fast to sample the full stations")
class Physical(unittest.TestCase):
    def test_three_counts(self):
        a, e, l = counts(1, 3, right="101")
        self.assertEqual(a.alarm, (37594, 49822, 62050))
        self.assertEqual(e.alarm, (25366,))
        self.assertEqual(l.alarm, ())
        self.assertEqual((a.visits[2].contact, a.visits[3].contact), (0, 1))
        for k, changed in ((2, e), (3, l)):
            old, new = a.visits[k], changed.visits[k]
            self.assertEqual(a.visits[:k], changed.visits[:k])
            self.assertEqual((old.operand, old.middle, old.contact),
                             (new.operand, new.middle, new.contact))
            self.assertEqual(code(old.result) ^ code(new.result), 1 << 3)
            through = PERIOD*k+12+852
            self.assertEqual(a.column[:through], changed.column[:through])
            self.assertEqual(changed.alarm, replay("100", arm(1, 3), edit=(k, "B")).alarm)

    def test_arbitrary_future(self):
        for s in ("101", "111"):
            for stream in ("1010", "001"):
                a = wire(s, stream, 0, right="001")
                b = replay(s, stream, edit=(0, "B"), right="001")
                self.assertEqual(a.alarm, b.alarm)
                self.assertEqual(a.visits[1:], b.visits[1:])
                self.assertEqual(ANCHOR in a.alarm, s == "101")
        self.assertRaises(ValueError, wire, "011", "1", 0)


if __name__ == "__main__":
    unittest.main()
