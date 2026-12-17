import unittest

from research.compass.overview.compass import LEFT, stock
from research.general.junction.junction import STEP, UNIT, background, detect, prepare, replay


class JunctionTest(unittest.TestCase):
    def test_all_orders(self):
        for k in range(4):
            for n in range(4):
                with self.subTest(k=k, n=n):
                    r = replay(k, n)
                    self.assertEqual(r.time, UNIT*min(k, n))
                    self.assertEqual(r.word, 426 if k<n else 123 if k>n else 122)
                    self.assertEqual(r.equal, int(k == n))

    def test_just_two_defects(self):
        for k, n in ((0, 0), (2, 1), (1, 7)):
            o, row = prepare(k, n)
            size = o + max(UNIT*k+8, STEP*n+31) + 1
            self.assertEqual(o, 1+UNIT*k)
            self.assertEqual(row & 1, 1-stock(-o))
            self.assertEqual((row >> (o+STEP*n)) % 2**31, LEFT)
            elsewhere = ((1 << size)-2) ^ (((1 << 31)-1) << (o+STEP*n))
            self.assertEqual((row ^ background(-o, size)) & elsewhere, 0)

    def test_continuation(self):
        for k in (0, 1, 2):
            for n in (k, k+1, k+5):
                for flip in (False, True):
                    with self.subTest(k=k, n=n, flip=flip):
                        r = replay(k, n, '00101', flip)
                        self.assertEqual(r.equal, int(k == n))
                        self.assertEqual(r.counts, (1, 2, 3, 0, 0, 1)
                                         if (k == n) ^ flip else (0, 0, 0, 1, 2, 0))

    def test_same_left_and_first_report(self):
        control = []
        for n in range(5):
            origin, row = prepare(2, n, '101')
            control.append(row % (1 << origin))
            t, word, _ = detect(origin, row)
            self.assertEqual((t, word), replay(2, n)[:2])
        self.assertEqual(len(set(control)), 1)

    def test_invalid(self):
        for args in ((-1, 1), (1, -1), (2, 1, '0'), (0, 2, 'x'), (0, 2, None, True)):
            with self.assertRaises(ValueError):
                replay(*args)


if __name__ == '__main__':
    unittest.main()
