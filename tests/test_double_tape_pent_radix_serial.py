import unittest

from research.double_tape_pent.radix_serial.double_tape_pent_radix_serial import PAIRS, PERIOD, replay


class RadixSerialTest(unittest.TestCase):
    def test_sum_controls_station(self):
        for pair in PAIRS:
            with self.subTest(pair=pair):
                result = replay(0, pair, steps=3)
                self.assertEqual(result.tick, PERIOD+550)
                self.assertEqual(result.pending, "01")
                self.assertEqual(result.before, "01")
                self.assertEqual(result.entered, pair)
                self.assertEqual(result.packet, pair.count("1"))
                self.assertEqual(result.station, (3, 4, 0)[result.packet])

    def test_double_change(self):
        baseline = replay(0, "01", steps=6)
        changed = replay(1, "10", steps=6)
        self.assertEqual((baseline.gaps, baseline.pulses), ((), ()))
        self.assertEqual(changed.column, baseline.column)

    def test_single_change(self):
        n, steps = 1, 9
        index = 2*n+1
        for pair in ("00", "11"):
            result = replay(n, pair, steps=steps)
            self.assertEqual(result.pulses, tuple(j*PERIOD+6034 for j in range(index, steps)
                                                 if ((j-index) % 4 < 2) == (pair == "11")))

    def test_input_checks(self):
        for n, pair in ((-1, "11"), (3, "00"), (0, "1")):
            with self.assertRaises(ValueError):
                replay(n, pair, steps=8)


if __name__ == "__main__":
    unittest.main()
