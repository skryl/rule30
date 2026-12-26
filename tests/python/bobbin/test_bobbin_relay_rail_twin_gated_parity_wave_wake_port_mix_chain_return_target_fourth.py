"""Generated three-output commands and transfers to a fourth digit."""
import unittest
from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_fourth as fourth


ORBIT = (fourth.ROOT.parent / "orbit_fast").is_file()


class FourthTests(unittest.TestCase):
    def test_syntax(self):
        words = [fourth.commands(h) for h in range(16)]
        self.assertEqual(len(set(words)), 16)
        self.assertTrue(all(len(s) == 44 and set(s) <= set("0123") for s in words))
        for h in (-1, 16):
            with self.assertRaises(ValueError):
                fourth.commands(h)

    def test_characteristics(self):
        for c in (0, 1):
            for t, src, delay, value, sign in fourth.launches(c):
                self.assertEqual(src+2*delay+2, fourth.ADDRESS[c])
                pulse = fourth.PULSES[c] >> ((t+delay) % 24) & 1
                self.assertEqual(value ^ sign, pulse)

    @unittest.skipUnless(ORBIT, "make orbit_fast")
    def test_all_phases(self):
        self.assertEqual(fourth.verify_menu()[1], 128)
        self.assertEqual(fourth.verify_menu(direct=True)[1], 8)


if __name__ == "__main__":
    unittest.main()
