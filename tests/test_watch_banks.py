import unittest

from research.watch.banks import watch_banks as banks


class Banks(unittest.TestCase):
    def test_seed(self):
        for extra in (0, 1, 0xACDC << 200):
            for a in (0, 1):
                for b in (0, 1):
                    x = banks.seed(a, b, extra)
                    self.assertEqual(x >> 12 & 1, a)
                    self.assertEqual(x >> 14 & 1, b)
                    self.assertEqual(x >> 60, extra)
                    self.assertEqual(banks.lanes(x), (0, 0, 0))
                    sample = banks.steady(a, b, 100, extra)
                    self.assertEqual(sample[0], (41, *banks.route(1-a, 1-(a ^ b))))
                    self.assertEqual(sample[-1], (837, *banks.route(1-a, a ^ b)))

    def test_transfer(self):
        for n in (0, 1, 10):
            for a in (0, 1):
                for b in (0, 1):
                    r = banks.replay(a, b, n, "1?", extra=0xFFE001)
                    if a != b:
                        self.assertEqual(r.first, 66 + 8*n)
                        self.assertFalse(r.writes)
                    else:
                        self.assertEqual(r.writes[0], (90+8*n, 1-a, "1"))
                        self.assertEqual(r.writes[1], (190+8*n, a, "?"))
                        if a:
                            self.assertEqual(r.first, 191 + 8*n)
                        else:
                            self.assertIsNotNone(r.stable)

    def test_polls(self):
        for g, poll in enumerate(banks.POLLS):
            for i in range(4):
                a, b = i & 1, i >> 1
                answer = g >> ((a ^ b) + 2*(1-a)) & 1
                r = banks.replay(a, b, 5, gate=g, extra=0xBBAA)
                if answer:
                    self.assertEqual(r.first, 80 + sum(1+p for p in poll))
                else:
                    self.assertIsNotNone(r.stable)

    def test_diagnostic(self):
        original = banks.steady(0, 0, 150)
        for j in (0, 13, 101):
            changed = banks.steady(0, 0, 150, flip=j)
            for i, (a, b) in enumerate(zip(original, changed)):
                self.assertEqual(a[:3], b[:3])
                self.assertEqual(a[3] ^ b[3], int(i >= 2*j))
        self.assertIsNotNone(banks.replay(0, 0, 5, "-").stable)
        self.assertEqual(banks.replay(0, 0, 5, "-", flip=True).first, 106)

    def test_computed(self):
        r = banks.replay(1, 1, 5, "1?", computed=True)
        self.assertEqual(r.writes[0], (6090, 0, "1"))
        self.assertEqual(r.first, 6191)

    def test_validation(self):
        with self.assertRaises(ValueError):
            banks.steady(1, 1, 1, flip=0)
        with self.assertRaises(ValueError):
            banks.replay(0, 0, -1)
        with self.assertRaises(ValueError):
            banks.replay(0, 0, 0, gate=16)


if __name__ == "__main__":
    unittest.main()
