"""Cross-check the autonomous clock templates, count law, and physical zero gate."""
from itertools import product
import re
import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_clock as clock

ROOT = clock.transfer.wave.REPO_ROOT
ORBIT = (ROOT / "orbit_fast").is_file()
PRELOAD = (ROOT / "preload_fast").is_file()


class CountdownTests(unittest.TestCase):
    def test_patches(self):
        src = ROOT / "Rule30" / "BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockStock.lean"
        patches = [int(h, 16) for h in re.findall(r"=> (0x[0-9a-f]+)", src.read_text())]
        expected = [int(clock.automatic(g, w), 2) for g, w in product(range(16), range(2))]
        self.assertEqual(patches, expected)
        self.assertEqual(len(clock.TAIL), 32)

    def test_invalid(self):
        for args in ((-1, 1), (16, 0), (8, 2)):
            with self.assertRaises(ValueError):
                clock.automatic(*args)
        with self.assertRaises(ValueError):
            clock.verify_auto(0)

    @unittest.skipUnless(ORBIT, "make orbit_fast")
    def test_recurrence(self):
        self.assertEqual(clock.verify_auto(24)[1:], (64, 24, 221))

    @unittest.skipUnless(ORBIT, "make orbit_fast")
    def test_zero_sensitivity(self):
        # A separate intervention diagnostic. Every normal orbit is tested above.
        for g, b, w in product(range(16), range(2), range(2)):
            row = clock.Row(clock.automatic(g, w)+f"110{b}", -384, clock.TAIL)
            s = 120+5*(b+2*clock.binary.apply(g, b, w))
            reads = [(s, 30-s, 3), (s+1, 31-s, 1)]
            self.assertEqual(clock.sample(row, reads)[1], ["110", "0"])
            self.assertEqual(clock.sample(row, reads, flip=(s, 30-s))[1], ["110", "1"])

    @unittest.skipUnless(ORBIT and PRELOAD, "make preload_fast orbit_fast")
    def test_generated(self):
        out = clock.verify(loops=6)
        self.assertEqual((out.initial, out.stored), ("2221", "1110"))
        self.assertEqual((out.loaded, out.active, out.final), (36983, 37068, 37193))


if __name__ == "__main__":
    unittest.main()
