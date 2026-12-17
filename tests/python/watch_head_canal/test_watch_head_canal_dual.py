import unittest

from research.watch_head_canal.dual.watch_head_canal_dual import shortest, verify


class DualTests(unittest.TestCase):
    def test_dual_overlap(self):
        self.assertEqual(verify(), (148, 89, 129))

    def test_dual_shortest(self):
        self.assertEqual(shortest(), dict(
            tap=-13, skew=1536, negative=1, profile=103, phase=1,
            early=27695250, late=27695254, pin=2880308239, miss=5788311744))


if __name__ == "__main__":
    unittest.main()
