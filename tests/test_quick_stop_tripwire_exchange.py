import unittest

from research.quick_stop.tripwire_exchange.quick_stop_tripwire_exchange import Observation, observe


class TripwireExchangeTests(unittest.TestCase):
    early = Observation("0101", 792, 825, 846)
    late = Observation("0010", 836, 869, 890)

    def test_natural(self):
        self.assertEqual(observe(), self.early)
        self.assertEqual(observe(packet=False), self.late)

    def test_data_and_packet(self):
        for word in range(8):
            with self.subTest(data=word):
                self.assertEqual(observe(word), self.late if word & 3 else self.early)
                self.assertEqual(observe(word, True), self.early)
                self.assertEqual(observe(word, False), self.late)

    def test_invalid(self):
        for word in (-1, 8, 4.0, "100"):
            with self.assertRaises(ValueError):
                observe(word)
        with self.assertRaises(ValueError):
            observe(packet=2)


if __name__ == "__main__":
    unittest.main()
