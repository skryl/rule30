from itertools import product
import unittest

from research.compass_bell.seven_socket.compass_bell_aperture_seven_socket import encode, replay


class TimedCollision(unittest.TestCase):
    def test_two_sites(self):
        for n in (0, 3):
            x = encode(n, 0, 0)
            for a, b in product(range(2), repeat=2):
                y = encode(n, a, b)
                self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
                changed = {i+x.start for i, (u, v) in enumerate(zip(x.data, y.data)) if u != v}
                self.assertEqual(changed, {15*n+i for i, v in ((152, a), (182, b)) if v})

    def test_outcomes(self):
        for n in (0, 3):
            for a, b in product(range(2), repeat=2):
                self.assertEqual(replay(n, a, b, raw=True) is not None, bool(a or b))
                self.assertEqual(replay(n, a, b) is not None, a != b)


if __name__ == "__main__":
    unittest.main()
