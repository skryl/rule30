from itertools import product
import unittest

from research.compass_bell.seven_feedback.compass_bell_aperture_seven_pair import encode, evaluate, replay


class GeneratedPair(unittest.TestCase):
    def test_binary_gates(self):
        for gate in (6, 8, 9):
            x = encode(0, gate, 0, 0)
            for a, b in product(range(2), repeat=2):
                y = encode(0, gate, a, b)
                changed = {i+x.start for i, (u, v) in enumerate(zip(x.data, y.data)) if u != v}
                self.assertEqual(changed, {i for i, v in ((1037, a), (1052, b)) if v})
                pair, t = replay(0, gate, a, b)
                self.assertEqual(pair, (not a or b, a == b))
                self.assertEqual(t, 5956 if evaluate(gate, *pair) else None)

    def test_read_later(self):
        for a, b in product(range(2), repeat=2):
            pair, t = replay(3, 12, a, b)
            self.assertEqual(pair, (not a or b, a == b))
            self.assertEqual(t, 6166 if a == b else None)


if __name__ == "__main__":
    unittest.main()
