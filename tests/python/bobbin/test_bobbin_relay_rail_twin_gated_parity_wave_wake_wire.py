"""Check the tick-zero contrast and the complete shortest eastward crossing."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_wire as wire


class WireTests(unittest.TestCase):
    def test_flip(self):
        x = wire.Row("101101", -3, "1001011", "10")
        for i in (-119, -4, -3, 0, 2):
            y = wire.alternative(x, i)
            self.assertEqual([q for q in range(-220, 50) if x[q] != y[q]], [i])

    def test_reject(self):
        x = wire.Row("0")
        with self.assertRaises(ValueError):
            wire.trace(x, 0, 50, 1, 10)
        with self.assertRaises(ValueError):
            wire.trace(x, 0, 50, 1, 3)
        with self.assertRaises(ValueError):
            wire.trace(x, 0, 0, 1, 99)

    @unittest.skipUnless((wire.write.wake.wave.REPO_ROOT / "preload_fast").is_file(), "make preload_fast")
    def test_transfer(self):
        for old in (0, 1):
            _, taps, a, b = wire.verify(old=old)
            self.assertEqual(taps, (30, 118))
            self.assertEqual(a.arrival-a.departure, 43)
            self.assertEqual(b.arrival-b.departure, 43)
            self.assertEqual(a.correction, b.correction)
            self.assertNotEqual(a.source, b.source)
            self.assertNotEqual(a.result, b.result)
            for v in (a, b):
                self.assertEqual(v.result, v.source ^ v.correction ^ old)


if __name__ == "__main__":
    unittest.main()
