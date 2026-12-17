from itertools import product
import unittest

from research.compass_bell.seven_feedback.compass_bell_aperture_seven_feedback import encode, replay


class Feedback(unittest.TestCase):
    def test_three_sites(self):
        for equal in (False, True):
            x = encode(0, False, False, equal)
            for a, b in product(range(2), repeat=2):
                y = encode(0, a, b, equal)
                self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
                changed = {i+x.start for i, (u, v) in enumerate(zip(x.data, y.data)) if u != v}
                self.assertEqual(changed, {i for i, v in ((1037, a), (1052, b)) if v})
                cell, t = replay(0, a, b, equal)
                self.assertEqual(cell, int(a == b))
                self.assertEqual(t, 5954 if (a != b) ^ equal else None)
                new_cell, other = replay(0, a, b, equal, edit=True)
                self.assertEqual(new_cell, cell)
                self.assertEqual(other, None if t else 5954)


if __name__ == "__main__":
    unittest.main()
