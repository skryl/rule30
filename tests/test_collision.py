import itertools
import unittest

from research.collision.overview import collision
from research.collision.chain.collision_chain import first


class Collision(unittest.TestCase):
    def test_two_disjoint_edits(self):
        base = collision.patch(0, 0)
        a = base ^ collision.patch(1, 0)
        b = base ^ collision.patch(0, 1)
        self.assertFalse(a & b)
        self.assertEqual((a.bit_count(), b.bit_count()), (10, 10))
        self.assertEqual(a << 20, b)
        self.assertEqual(collision.patch(1, 1), base ^ a ^ b)

    def test_first_joint_bit(self):
        pairs = list(itertools.product(range(2), repeat=2))
        for n in range(5):
            for values in itertools.product(pairs, repeat=n):
                answer = next((36+240*i for i, v in enumerate(values) if v == (1, 1)), None)
                self.assertEqual(first(values), answer)
        self.assertEqual(first([(0, 1)]*32 + [(1, 1)]), 36+32*240)
