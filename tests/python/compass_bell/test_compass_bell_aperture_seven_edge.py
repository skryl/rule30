from importlib.util import find_spec
import unittest

from research.compass_bell.seven_edge.compass_bell_aperture_seven_edge import (
    PERIOD, STONE, line, pulse, replay, source, stripe,
)


class PeriodicReceiver(unittest.TestCase):
    def test_replacement(self):
        self.assertEqual(PERIOD, "".join(str(line(0, i)) for i in range(1, 16)))
        for n in (1, 7, 20):
            row = pulse(n)
            self.assertEqual(len(row.data), 67)
            self.assertEqual(row.data, STONE)
            bits = "".join(str(row[i]) for i in range(2, 15*n+68))
            expanded = stripe(bits)
            for i in range(-40, 15*n+100):
                self.assertEqual(expanded[i], row[i])
                if not 15*n < i <= 15*n+67:
                    self.assertEqual(row[i], line(0, i))

    def test_veto_chain(self):
        for n in (1, 3, 25):
            result = replay(n)
            self.assertEqual(result.first, 70*n)
            self.assertEqual(result.requests, 10*n)
            self.assertEqual(result.vetoes, 10*n-1)
            self.assertIsNone(replay(n, silent=True).first)

    def test_diagnostic(self):
        self.assertEqual(replay(20, edit=50).first, 357)
        self.assertEqual(replay(20, edit=50, silent=True).first, 357)
        self.assertIsNone(replay(20, edit=199).first)

    @unittest.skipUnless(find_spec("numpy"), "compressed CTS uses NumPy")
    def test_periodic_source(self):
        a, b = source("10"), source("")
        self.assertTrue(a.marked)
        self.assertFalse(b.marked)
        self.assertEqual((a.scans, b.scans), (24363, 24363))
        self.assertEqual(a.bit_steps, 238787442364)
        self.assertEqual(b.bit_steps, 238789773936)
        self.assertEqual(b.remaining, 35139456)


if __name__ == "__main__":
    unittest.main()
