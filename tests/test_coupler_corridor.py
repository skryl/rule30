import unittest

from research.coupler.corridor.coupler_corridor import grow, replay


class CorridorTests(unittest.TestCase):
    def test_arbitrary_east(self):
        for suffix in ("", "0", "1", "101", "00100110101"):
            for depth in (1, 2):
                result = replay(depth, suffix)
                self.assertEqual(result.landings, (5*depth+1)*(5*depth+2)//2)
                self.assertEqual(result.fresh, 5*depth-3)
                self.assertIn(result.defect, (43, 51))

    def test_same_ends(self):
        p, q = (grow(3, suffix) for suffix in ("00011110", "11000110"))
        self.assertEqual((p.start, p.left, p.right), (q.start, q.left, q.right))
        self.assertEqual(p.data[-8:], "00011110")
        self.assertEqual(q.data[-8:], "11000110")
        self.assertEqual(len(p.data), len(q.data))

    def test_scalar(self):
        result = replay(1, "1010011", "python")
        self.assertEqual((result.defect, result.last), (43, 275))

    def test_limits(self):
        with self.assertRaises(ValueError):
            grow(0, "0")


if __name__ == "__main__":
    unittest.main()
