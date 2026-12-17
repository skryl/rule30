import unittest

from research.compass_bell.seven_spark import compass_bell_aperture_seven_spark as spark


class LiteralTrigger(unittest.TestCase):
    def test_same_tails(self):
        left, a, right = spark.encode(0)
        west, b, east = spark.encode(1)
        self.assertEqual((left, right), (west, east))
        self.assertEqual((len(left), len(a), len(b)), (2145, 157, 157))
        self.assertEqual([i-4 for i in range(len(a)) if a[i] != b[i]], [0])
        self.assertEqual((a[4], b[4]), (0, 1))

    def test_unedited(self):
        self.assertEqual(spark.replay(0, 9000), [])
        self.assertEqual(spark.replay(1, 9000), list(range(17, 9000, 30)))

    def test_diagnostic(self):
        for n in (0, 1, 5, 14, 143, 500):
            end = 15*n+300
            self.assertEqual(spark.replay(0, end, 15*n), list(range(15*n+17, end, 30)))


if __name__ == "__main__":
    unittest.main()
