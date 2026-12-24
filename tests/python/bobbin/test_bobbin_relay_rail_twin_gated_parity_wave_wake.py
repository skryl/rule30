"""The arithmetic signal disturbs the period-28 background and launches deeper clocks."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake as wake


class WakeTests(unittest.TestCase):
    def test_clock(self):
        self.assertEqual([wake.clock(i) for i in range(4)], [4, 8, 16, 32])
        with self.assertRaises(ValueError):
            wake.clock(-1)

    def test_absolute_phase(self):
        for base in wake.wave.EXAMPLES:
            t = wake.wave.date(base)
            for i in range(40):
                b = wake.wave.band(t+i, 27)
                self.assertEqual(b ^ wake.wave.band(t+i, 1), wake.wave.band(t+i+1, 27))
            self.assertEqual(wake.wave.band(t, 27), 1)

    @unittest.skipUnless((wake.wave.REPO_ROOT / "preload_fast").is_file(), "make preload_fast")
    def test_register(self):
        run = wake.verify(*wake.EXAMPLES[0])
        self.assertEqual(run.taps, (30, 118))
        self.assertEqual(run.ready, run.start+944)
        self.assertEqual(sorted(run.words[:4]), list(range(4)))
        self.assertEqual(run.words[:4], run.words[4:])

    @unittest.skipUnless((wake.wave.REPO_ROOT / "preload_fast").is_file(), "make preload_fast")
    def test_control(self):
        with self.assertRaisesRegex(ValueError, "matches the background"):
            wake.verify(1228, 0, ())
        switched = wake.verify(*wake.EXAMPLES[2])
        self.assertEqual(switched.taps, (30, 118))


if __name__ == "__main__":
    unittest.main()
