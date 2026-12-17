import unittest

from research.watch_head_canal.stem.watch_head_canal_stem import check, field, header, hop, program


class StemTests(unittest.TestCase):
    def test_single_raw_cell(self):
        for p in (0, 1, 5, 24, 80):
            a, b = header(1, p), header(1, p + 1)
            self.assertEqual(a ^ b, 7 << (47 + 2*p))
            self.assertEqual(hop(a) ^ hop(b), 1 << (49 + 2*p))
            self.assertEqual(hop(hop(field(p))), field(p))

    def test_arbitrary_common_shape(self):
        for p in (0, 3, 20):
            for m in (0, 1, 15, 60):
                for bit in (0, 1):
                    self.assertEqual(list(map(len, program(p, m, bit).rules)),
                                     [0, 2*p + 1, 4*m + 5, 0])
                for a in (0, 1):
                    self.assertEqual(check(p, m, a, ticks=1024),
                                     (("empty", 4*m + 8), ("mark", 4*m + 11)))

    def test_original(self):
        self.assertEqual(field(3), 0x354)
        with self.assertRaises(ValueError):
            check(-1, 0)
