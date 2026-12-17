"""Literal flag reception, diagnostics in moving data and repeated deliveries."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.reel_station_siren.double_relay_reel_station_siren import FLAG, PERIOD, faults, replay
from research.hidden_tile.holly.hidden_tile_holly import PHASES, SPIN, word
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import ARRIVE, packet
from research.general.orbits.orbits import EXE
from research.general.packets.relay import evolve


class Local(unittest.TestCase):
    def test_alphabet(self):
        for phase, sent, received in ((0, FLAG, FLAG), (6, "0000", "1000"), (3, "1000", "0100")):
            z = evolve(SPIN | (PHASES[(phase+6) % 9] << 19), 1)
            self.assertEqual(word((z >> 21) & 15, 4)[::-1], sent)
            self.assertEqual(packet(ARRIVE[phase])[6:10], received)

    def test_erasure(self):
        z = evolve(SPIN | (PHASES[6] << 19), 1)
        self.assertEqual(z, 852672519)
        for b in (0, 1):
            self.assertEqual(evolve((z << 1) | b, 12) & 1, b)
            self.assertEqual(evolve(((z ^ (1 << 23)) << 1) | b, 12) & 1, b)
        for east in range(512):
            value = (z & ((1 << 28)-1)) | (east << 28)
            self.assertEqual(evolve(value ^ (1 << 23), 12) & 2047, 352)

    def test_faults(self):
        self.assertRaises(ValueError, faults, 0, ())
        self.assertRaises(ValueError, faults, 2, (1,))
        self.assertRaises(ValueError, faults, 2, (-1,))
        self.assertEqual(faults(6, (0, 1)), ((102, -43), (24558, -43)))


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(),
                     "build orbit_fast and preload_fast for complete flights")
class Physical(unittest.TestCase):
    def test_same_seed(self):
        normal = replay(6, right="1011")
        changed = replay(6, (0,), right="1011")
        self.assertEqual(normal.hits, (910, 37594))
        self.assertEqual(changed.hits, (25366, 62050))
        self.assertEqual(normal.column[:910], changed.column[:910])
        self.assertEqual((changed.passes[0].sent, changed.passes[0].received), (FLAG, "1000"))
        self.assertEqual(changed.passes[2].received, FLAG)
        self.assertEqual({v.sent for v in changed.passes}, {"0000", "1000", FLAG})

    def test_burst_and_late(self):
        burst = replay(6, (0, 1))
        self.assertEqual(burst.hits, (4*PERIOD+910,))
        self.assertEqual(tuple(v.fault for v in burst.passes), (True, False, True, False, False, False))
        late = replay(6, (1,))
        self.assertEqual(late.hits, (910, 5*PERIOD+910))
        self.assertEqual(late.flips, ((3*PERIOD+102, -43),))


if __name__ == "__main__":
    unittest.main()
