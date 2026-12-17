"""Both generated child flags are live on the first and later passes."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.reel_station_joint.double_relay_reel_station_joint import (
    PACKETS, PERIOD, STRIP, changes, date, replay,
)
from research.general.orbits.orbits import EXE
from research.general.packets.relay import evolve


class Local(unittest.TestCase):
    def test_pair(self):
        self.assertEqual(STRIP >> 16 & 255, 0b01100110)
        for pair, packet in PACKETS.items():
            with self.subTest(pair=pair):
                z = STRIP ^ sum(1 << (site+90) for _, site in changes(pair, 0))
                self.assertEqual(evolve(z, 12) & (2**17-1), packet & (2**17-1))
                for t in range(12):
                    self.assertEqual(evolve(z, t) & 3, evolve(STRIP, t) & 3)

    def test_changes(self):
        self.assertEqual(changes("01", 0), ((12382, -72),))
        self.assertEqual(changes("10", 1), ((24610, -69),))
        self.assertEqual(changes("00", 3), ((49066, -72), (49066, -69)))
        self.assertEqual(changes("11", 4), ())
        self.assertRaises(ValueError, replay, "x")
        self.assertRaises(ValueError, replay, "01", -1)
        self.assertRaises(ValueError, replay, following=-1)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(),
                     "build orbit_fast and preload_fast to replay the cone")
class Physical(unittest.TestCase):
    def test_joint(self):
        for k in (0, 2):
            prefix = tuple(13138+j*PERIOD for j in range(k))
            selected = 13138+k*PERIOD
            tail = (selected+PERIOD, selected+2*PERIOD)
            normal = replay("11", k, right="01101")
            self.assertEqual(normal.starts, prefix+(selected,)+tail)
            self.assertEqual(normal.children, ("01100110",)*(k+3))
            for pair, alarms in (("00", normal.starts), ("01", prefix+tail), ("10", prefix)):
                with self.subTest(k=k, pair=pair):
                    r = replay(pair, k, right="01101")
                    self.assertEqual(r.starts, alarms)
                    self.assertEqual(r.words, normal.words)
                    self.assertEqual(r.column[:date(k)+779], normal.column[:date(k)+779])
                    self.assertNotEqual(r.packet, normal.packet)

    def test_eastern_continuation(self):
        for right in ("0000001", "111", "00111"):
            r = replay("01", 1, following=1, right=right)
            self.assertEqual(r.arrivals, ("0100", "0110", "0001", "0110"))


if __name__ == "__main__":
    unittest.main()
