from itertools import product
import unittest

from research.bobbin.relay.bobbin_relay_rail_reenter import branch, reenter


class Reenter(unittest.TestCase):
    def test_gate(self):
        for w in ("0", "1", "00110011", "01011011"):
            for a, b in product((0, 1), repeat=2):
                self.assertNotEqual(branch(a, b, w), branch(a, b, w, flip=True))

    def test_fresh(self):
        f = [(1, 1, 0), (1, 1, 0), (1, 0, 0), (0, 1, 1)]
        for i in range(3):
            self.assertEqual(reenter(f, i),
                             (123-42*i, int(i != 1), (1, 1, 1), (0, 0, 1)))

    def test_live_input(self):
        for p in product((0, 1), repeat=2):
            t, bit, untouched, flipped = reenter([(0, 0, 0), (0, 0, 0)], 0, p)
            self.assertEqual((t, bit), (39, p[0] | p[1]))
            self.assertEqual(untouched, (*p, 0))
            self.assertEqual(flipped, (1-p[0], 1-p[1], 0))


if __name__ == "__main__":
    unittest.main()
