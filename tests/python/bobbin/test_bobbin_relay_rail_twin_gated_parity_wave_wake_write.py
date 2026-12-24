"""Observe real hold/toggle decisions and compare simultaneous lower words."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_write as write


class WriteTests(unittest.TestCase):
    def test_limits(self):
        with self.assertRaises(ValueError):
            write.verify(696, 0, (), levels=1)
        with self.assertRaises(ValueError):
            write.audit(["000"]*9, 1)

    def test_odd(self):
        for truth in ("1000", "0100", "0010", "0001", "1110", "1101", "1011", "0111"):
            for j in (1, 2):
                self.assertTrue(any(a != truth[i ^ j] for i, a in enumerate(truth)))

    @unittest.skipUnless((write.wake.wave.REPO_ROOT / "preload_fast").is_file(), "make preload_fast")
    def test_gate(self):
        for g in range(2):
            r = write.verify(696, 0, (), g)
            self.assertEqual(r.taps, (30, 118))
            self.assertEqual(r.truth.count("1"), 1)
            _, a, b, c, d = r.rounds
            self.assertEqual({w[1:] for w in (a, b, c, d)}, {"00", "01", "10", "11"})
            self.assertEqual(a[2], b[2])
            self.assertNotEqual(a[0], b[0])
            self.assertNotEqual(a[1], b[1])


if __name__ == "__main__":
    unittest.main()
