import unittest
from itertools import product

from research.double_relay_bobbin_track.post_flash_logic.double_relay_bobbin_track_post_flash_logic import pins, stationary


class LiveLogic(unittest.TestCase):
    def test_stationary_nor(self):
        for a, b, e, f in product((0, 1), repeat=4):
            self.assertEqual(stationary(a, b, e, f), (a ^ e, b ^ f, 1 - ((a ^ e) | (b ^ f))))

    def test_triples(self):
        for a, c, b in product((0, 1), repeat=3):
            v = a & (c | b)
            for east in ("0", "1", "001101011"):
                gate, output, next_inputs = pins(a, c, b, east=east)
                self.assertEqual(output, "1" if gate == "00" else "0")
                self.assertEqual(output, str(v))
                self.assertEqual(next_inputs, f"{1-v}{v}{1-v}")


if __name__ == "__main__":
    unittest.main()
