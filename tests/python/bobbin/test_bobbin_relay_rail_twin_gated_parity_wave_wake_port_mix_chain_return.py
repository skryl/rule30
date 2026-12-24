"""Terminal strip inversion and end-to-end Rule 30 readout."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return as transfer


AVAILABLE = (transfer.wave.REPO_ROOT / "preload_fast").is_file()


class ReturnTests(unittest.TestCase):
    def test_bad_input(self):
        with self.assertRaises(ValueError):
            transfer.terminal_row(40, 33, 9, "0"*10)
        with self.assertRaises(ValueError):
            transfer.verify(rounds=0)

    @unittest.skipUnless(AVAILABLE, "make preload_fast")
    def test_inverse(self):
        for drive in ("2", "301121", "01233123310"):
            target = "101101001010001"
            actual = transfer.inverse(drive, target)
            for d in drive:
                bits = list(map(int, actual))
                bits.extend([int(d) & 1, int(d) >> 1])
                actual = "".join(str(a ^ (b | c)) for a, b, c in zip(bits, bits[1:], bits[2:]))
            self.assertEqual(actual, target)

    @unittest.skipUnless(AVAILABLE, "make preload_fast")
    def test_both_outputs(self):
        out = transfer.verify(rounds=4)
        self.assertEqual(out.taps, (30, 118))
        self.assertEqual(out.terminal, 36985)
        self.assertEqual((out.recovered, out.nor), ("0001", "0001"))


if __name__ == "__main__":
    unittest.main()
