import unittest

from research.copper_guard.harbor_twin.copper_guard_harbor_twin import HEAD, LEFT, LINK, initial, replay


class HarborTwinTests(unittest.TestCase):
    def test_sites(self):
        zero, one = initial(0), initial(1)
        self.assertEqual([zero.left, one.left], [LEFT, LEFT])
        self.assertEqual((zero.right, one.right), ("0", "0"))
        self.assertEqual([i+1 for i, (a, b) in enumerate(zip(zero.data, one.data)) if a != b], [63])
        self.assertEqual((zero[HEAD], one[HEAD], zero[63], one[63], LINK), (0, 0, 0, 1, 2619))

    def test_fifth(self):
        for b in (0, 1):
            result = replay(b)
            self.assertEqual(result.returns[5], 7*b)
            self.assertEqual((result.hit, result.seal), (16566, None) if b else (None, 16560))
            self.assertGreater(len(result.returns), 32)

    def test_diagnostic(self):
        for b in (0, 1):
            result = replay(b, flip=True)
            self.assertEqual(result.returns[5], 7*b)
            self.assertEqual((result.hit, result.seal), (None, 18760) if b else (17206, None))
            self.assertGreater(len(result.returns), 32)
