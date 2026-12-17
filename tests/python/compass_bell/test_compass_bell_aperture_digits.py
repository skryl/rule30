from itertools import product
from unittest import TestCase

from research.compass_bell.digits.compass_bell_aperture_digits import encode, lengths, parts, replay, source, tape


class TestBellApertureDigits(TestCase):
    def test_regenerations(self):
        for h, m, n, p, q in product(range(4), range(4), range(4), range(2), range(2)):
            word = tape(h, m, n, p, q)
            self.assertEqual(parts(h, word), (m, n, p, q))
            j, waves = source(word)
            self.assertEqual(j is None, m == n and p == q)
            self.assertEqual(waves[0], (len(word), (2*m+p) << h, (2*n+q) << h))
            for (i, a, b), v in zip(waves, waves[1:]):
                self.assertEqual(a % 2, b % 2)
                self.assertEqual(v, (i+3*(a+b+2), a//2, b//2))
            if j is not None:
                self.assertLessEqual(j+48, 5*len(word))
                self.assertGreater(len(waves), h)
                self.assertNotEqual(waves[-1][1] % 2, waves[-1][2] % 2)

    def test_literal_positions(self):
        h, m, n = 1, 3, 4
        d, _ = lengths(h, m, n)
        base = encode(h, tape(h, m, n, 0, 0))
        for p, q in product(range(2), repeat=2):
            row = encode(h, tape(h, m, n, p, q))
            self.assertEqual((row.left, row.right, row.start), (base.left, base.right, base.start))
            a = 33+12*d-row.start
            self.assertEqual(row.data.ljust(a+2, "0"), base.data[:a]+f"{p}{q}")

    def test_compact(self):
        for m, n, p, q in product(range(3), range(3), range(2), range(2)):
            t = replay(1, m, n, p, q, "python", compact=True)
            self.assertEqual(t.first is None, (m, p) == (n, q))
            if m != n:
                self.assertEqual(t.first, 60*min(m, n)+60+int(n < m))

    def test_synchronized(self):
        h = 1
        for m, p, q in product(range(2), range(2), range(2)):
            d, _ = lengths(h, m, m)
            a = replay(h, m, m, p, q, change=d-1)
            b = replay(h, m, m, p, q, "python", change=d-1)
            self.assertEqual((a.first, a.changed), (b.first, b.changed))
            self.assertEqual(a.crossings, d)
            self.assertEqual(a.first if p != q else a.changed, 30*d+91)
            self.assertIsNone(a.changed if p != q else a.first)

    def test_unequal(self):
        for m, n in ((1, 4), (4, 1)):
            a = replay(2, m, n, 0, 0)
            self.assertEqual(a.first, 30*min(lengths(2, m, n))+60+int(n < m))
            self.assertGreaterEqual(a.first, 2*a.mark)

    def test_input_check(self):
        for w in ("", "000000", "100100000010000000000001", "000000000010000001"):
            with self.assertRaises(ValueError):
                parts(0, w)
        with self.assertRaises(ValueError):
            replay(0, 0, 1, 0, 1, change=0)
