import unittest
from itertools import product

from research.coupler.surge.coupler_surge import amplify, crossing


class SurgeTests(unittest.TestCase):
    def test_orders(self):
        for data, tail, n in product(("", "0", "10", "11"), ("", "0", "1"), range(3)):
            for b, flip in ((0, False), (1, False), (0, True)):
                x = crossing(0, b, n, tail=tail, data=data, flip=flip)
                want = not (b or flip)
                self.assertEqual(x.passed, want)
                self.assertTrue(all(x.knock(a) == want for a in range(x.lag)))

    def test_moving(self):
        for j in range(2):
            a = crossing(j, 0, 0)
            b = crossing(j, 0, 2)
            self.assertEqual(b.tick-a.tick, b.column-a.column)
            self.assertEqual(b.columns, a.columns)
            self.assertTrue(all(b.knock(i) for i in range(j+1)))
            self.assertFalse(crossing(j, 0, 2, flip=True).knock(j))

    def test_train(self):
        x = amplify(0, 3)
        self.assertEqual((x.tick, x.column, x.lag), (16385, 16377, 6))
        self.assertTrue(x.passed)
        self.assertEqual(x.columns[-1], "00000000011")
