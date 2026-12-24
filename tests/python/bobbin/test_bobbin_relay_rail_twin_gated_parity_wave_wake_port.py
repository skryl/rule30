"""Check the input codec and a physically supplied debit at a fixed date."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_port as port


class PortTests(unittest.TestCase):
    def test_triangular(self):
        # Artificial words only for the pure integer encoder.
        rows = [f"{(k ^ (k << 1)) % 8:03b}"[::-1] for k in range(8) for _ in range(4)]
        for phase in range(4):
            for w in range(8):
                k = port.index(rows, (0, 1, 2), w, phase)
                self.assertEqual((k ^ (k << 1)) % 8, w)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            port.index([], (), 1, 0)
        with self.assertRaises(ValueError):
            port.index([], (), 0, 4)
        with self.assertRaises(ValueError):
            port.receiver(1228, 0, "")

    @unittest.skipUnless((port.wave.REPO_ROOT / "preload_fast").is_file(), "make preload_fast")
    def test_joint(self):
        r = port.verify()
        self.assertEqual(r.taps, (30, 118))
        self.assertIn(r.truth, ("10", "01"))
        self.assertEqual({(w, b) for w, _, _, b, _ in r.cases},
                         {(0, 0), (0, 1), (1, 0), (1, 1)})
        for w, i, j, b, y in r.cases:
            self.assertEqual(i-int(j != 0), b)
            self.assertEqual(y, b ^ int(r.truth[w]))


if __name__ == "__main__":
    unittest.main()
