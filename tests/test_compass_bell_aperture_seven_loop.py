from itertools import product
import unittest

from research.compass_bell.seven_loop.compass_bell_aperture_seven_loop import replay


class RecurrentComputation(unittest.TestCase):
    def test_unprepared_links(self):
        for n in (1, 8):
            for a, b in product(range(2), repeat=2):
                self.assertEqual(replay(n, a, b), (10*n, (784, 770, 763, 882)[a+2*b]+70*n))

    def test_controlled_links(self):
        for a, b in product(range(2), repeat=2):
            self.assertEqual(replay(3, a, b, 6), (30, None if b else 985))
            self.assertEqual(replay(3, a, b, 8), (30, 985 if a and b else None))


if __name__ == "__main__":
    unittest.main()
