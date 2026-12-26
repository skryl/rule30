"""Generated counter transfer and stationary-in-frame address updates."""
from itertools import product
import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_fusion as fusion


ROOT = fusion.transfer.wave.REPO_ROOT
ORBIT = (ROOT / "orbit_fast").is_file()
PRELOAD = (ROOT / "preload_fast").is_file()


class FusionTests(unittest.TestCase):
    def test_syntax(self):
        words = [fusion.commands(g, h) for g, h in product(range(16), repeat=2)]
        self.assertEqual(len(set(words)), 256)
        self.assertTrue(all(len(s) == 44 and set(s) <= set("0123") for s in words))
        for g, h in ((-1, 1), (16, 0), (1, 16)):
            with self.assertRaises(ValueError):
                fusion.commands(g, h)

    def test_three_cycle(self):
        col = fusion.chain.state("001111"[::-1]+fusion.TILE[::-1]*2)
        pairs = []
        for _ in range(6):
            pairs.append(2*(col & 1)+(col >> 1 & 1))
            col = col >> 2 ^ (col >> 1 | col)
        self.assertEqual(pairs, [3, 0, 2]*2)

    @unittest.skipUnless(ORBIT, "make orbit_fast")
    def test_complete_library(self):
        self.assertEqual(fusion.verify_library()[1], 1024)

    @unittest.skipUnless(ORBIT, "make orbit_fast")
    def test_charged_switch(self):
        self.assertEqual(fusion.verify_phase(0, 1)[1], ("0000", "1111"))
        self.assertEqual(fusion.verify_phase(15, 1)[1], ("1000", "0111"))

    @unittest.skipUnless(ORBIT and PRELOAD, "make preload_fast orbit_fast")
    def test_generated(self):
        x = fusion.verify(gate=8, w=1, pair=(1, 15), rounds=8)
        self.assertEqual((x.entry, x.switch, x.ready), (36973, 37212, 37368))
        self.assertEqual((x.selectors, x.payloads), ("1110", "1111"))


if __name__ == "__main__":
    unittest.main()
