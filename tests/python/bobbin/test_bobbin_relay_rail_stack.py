from itertools import product
import unittest

from research.bobbin.relay.bobbin_relay_rail_stack import EXAMPLE, history


class Stack(unittest.TestCase):
    def test_frames(self):
        for a, c, x, y, b in product((0, 1), repeat=5):
            pair = (a ^ x, c ^ y)
            out = history([(x, y, b)], (a, c))
            self.assertEqual(out, [(24, 0, (*pair, b), (pair[0] | pair[1]) ^ b)])

    def test_order(self):
        self.assertEqual(history(EXAMPLE), [
            (24, 4, (0, 1, 0), 1),
            (66, 3, (1, 1, 1), 0),
            (108, 2, (0, 0, 1), 1),
            (150, 1, (0, 1, 0), 1),
            (192, 0, (1, 0, 1), 0),
        ])

    def test_edited_write(self):
        ordinary = history(EXAMPLE)
        for j, side in product(range(len(EXAMPLE)), (0, 1)):
            i = len(EXAMPLE)-1-j
            replay = history(EXAMPLE, edit=(j, side))
            before = ordinary[i][2]
            after = replay[i][2]
            self.assertEqual(after[side], 1-before[side])
            self.assertEqual(after[1-side], before[1-side])
            self.assertEqual(ordinary[i][3] ^ replay[i][3], 1-before[1-side])


if __name__ == "__main__":
    unittest.main()
