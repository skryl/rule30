import unittest

from research.bobbin.logic_return.bobbin_logic_return_pump import (
    BLOCK, Witness, binary, classify, witness,
)


class PeriodTests(unittest.TestCase):
    def test_example(self):
        self.assertEqual(BLOCK, '10000100000100000010001000010000010')
        self.assertEqual([witness(1, 0, p) for p in range(1, 5)],
                         [(8, 11, 3), (8, 16, 4), (8, 11, 1), (8, 16, 2)])

    def test_every_small_period(self):
        for d in range(1, 7):
            for p in range(1, 5**d):
                n = 10**60+p
                a, b, k = witness(d, n, p)
                self.assertGreater(a, n)
                self.assertEqual(b-a, k*p)
                self.assertIn(k, (1, 2, 3, 4))
                self.assertTrue(classify(d, a))
                self.assertFalse(classify(d, b))

    def test_large_power_of_five(self):
        p = 2*5**255
        w = witness(256, 17, p)
        self.assertEqual(w.copies, 4)
        self.assertTrue(classify(256, w.first))
        self.assertFalse(classify(256, w.last))

    def test_boundaries(self):
        for args in [(0, 0, 1), (1, -1, 1), (1, 0, 0), (4, 0, 625)]:
            with self.assertRaises(ValueError):
                witness(*args)
        for args in [(0, 8), (2, 0), (2, 7), (-1, 1), (1, -2)]:
            with self.assertRaises(ValueError):
                classify(*args)

    def test_binary_terminals(self):
        for choice in (True, False):
            a, b = binary(0, Witness(4, 6, 1), choice)
            self.assertEqual((a.stop, b.stop), (choice, not choice))
            self.assertEqual(b.bits-a.bits, 70)


if __name__ == '__main__':
    unittest.main()
