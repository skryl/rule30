import unittest

from research.general.ruler_return.ruler_return import compare, ordinary, verify


class TestRulerReturn(unittest.TestCase):
    def test_table(self):
        verify()

    def test_singles(self):
        for i in range(5):
            rows = list(ordinary(i, 5))
            self.assertEqual(len(rows), 5)
            for x, y in zip(rows, rows[1:]):
                self.assertNotEqual(x[1], y[1])
                self.assertNotEqual(x[4], y[4])

    def test_pairs(self):
        for i in range(4):
            for m in (0, 1):
                rows = list(compare(i, 4, m))
                self.assertEqual(len(rows), 8)
                for t, b, a, z, u, v in rows:
                    self.assertEqual(a[0], z[0])
                    self.assertNotEqual(a[1], z[1])
                    self.assertEqual(a[2], z[2])
                    self.assertEqual(u ^ v, 1-b)
