"""Check a complete eastbound sequence of generated gates and their perturbation."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_wire_bus as bus


class BusTests(unittest.TestCase):
    def test_gate(self):
        self.assertEqual(bus.operations(("1000", "1010"), (0,)), (bus.Gate(1, 0, 1),))
        for bad in ("1000", "0010", "1110"):
            with self.assertRaises(AssertionError):
                bus.operations(("1000", bad), (0,))

    def test_mixed_delays(self):
        frames = [(bus.Gate(1, b, 1-b), bus.Gate(b, z, b ^ z))
                  for b in range(2) for z in range(2)]
        self.assertEqual(bus.parity_tables(frames, 1), ("01", "10"))
        with self.assertRaises(AssertionError):
            bus.parity_tables(frames[:2]*2, 1)
        with self.assertRaises(ValueError):
            bus.parity_tables(frames[1:], 1)

    @unittest.skipUnless((bus.wire.write.wake.wave.REPO_ROOT / "preload_fast").is_file(), "make preload_fast")
    def test_shared_path(self):
        run = bus.verify()
        self.assertEqual(run.taps, (30, 118))
        self.assertIn(run.tables[1], (("10", "10"), ("01", "01"), ("01", "10"), ("10", "01")))
        self.assertLess(run.altered_site, -908)


if __name__ == "__main__":
    unittest.main()
