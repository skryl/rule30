import unittest

from research.two.halve import two_halve as h


class Halving(unittest.TestCase):
    def test_every_value_one_capacity(self):
        m = 16
        for n in range(m+1):
            with self.subTest(n=n):
                visits = h.replay(m, n, word=n*41)
                self.assertTrue(all(a[0] < b[0] for a, b in zip(visits, visits[1:])))
                t, final = visits[-1]
                if n in (1, 2, 4, 8, 16):
                    self.assertEqual(final, h.State("stop", 0, 0))
                    self.assertEqual(t, 128*((n.bit_length()-1)*(m+1)+n)+59)
                else:
                    self.assertEqual(final.pc, "reject")
                starts = [(t, s.x+s.y) for t, s in visits if s.pc.endswith(".first")]
                expected = [(0, n)]
                while n and n % 2 == 0:
                    n //= 2
                    expected.append((128*len(expected)*(m+1), n))
                self.assertEqual(starts, expected)

    def test_same_reference_and_repeated_operand(self):
        for m in range(8):
            block = 2*(m+1)
            passes = h.levels(m)
            r = h.ruler(m)
            self.assertEqual(len(r), block*passes)
            self.assertEqual([i for i, b in enumerate(r) if b == "1"],
                             [block*k+2*(1 << k) for k in range(passes) if 1 << k <= m])
            for n in range(m+1):
                d = h.data(m, n)
                self.assertEqual(d, d[:block]*passes)
                self.assertEqual(d[:block:2], "1"*(n+1)+"0"*(m-n))
                self.assertEqual(d[1:block:2], "1"*n+"0"*(m-n+1))
                z = h.install(m, n)
                self.assertEqual((z.start, len(z.data)), (-1-256*len(r), 3+256*len(r)))

    def test_earns_swaps_and_silence(self):
        even = h.replay(10, 8)
        self.assertIn((129, h.State("x.earn", 6, 0)), even)
        self.assertIn((1408, h.State("y.first", 0, 4)), even)
        self.assertEqual(even[-1], (5307, h.State("stop", 0, 0)))
        self.assertEqual(h.replay(10, 6)[-1], (2177, h.State("reject", 1, 0)))

    def test_zero_one_and_truncation(self):
        self.assertEqual(h.replay(0, 0, backend="python")[-1], (1, h.State("reject", 0, 0)))
        self.assertEqual(h.replay(1, 1, ticks=186)[-1], (128, h.State("x.one", 0, 0)))
        self.assertEqual(h.replay(1, 1, ticks=187)[-1], (187, h.State("stop", 0, 0)))

    def test_invalid(self):
        for m, n in ((1, 2), (3, -1), (-1, 0)):
            with self.assertRaises(ValueError):
                h.install(m, n)
        with self.assertRaises(ValueError):
            h.replay(3, 2, ticks=-1)
