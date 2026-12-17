from itertools import product
import unittest

from research.watch_head_canal.solo_trident import watch_head_canal_solo_trident as trident


class TridentTests(unittest.TestCase):
    def test_all_short_antiperiodic_traces(self):
        for d in range(4):
            q = 1 << d
            for word in range(1 << (2*q)):
                def read(i):
                    return (word >> (i % (2*q)) ^ (i // (2*q))) & 1
                t, p = trident.seek(read, d)
                self.assertLess(t, 4*q)
                self.assertEqual(sorted(trident.selector(p, m) for m in range(4)), list(range(4)))

    def test_source(self):
        path = list(trident.classes("00100", "00000", 300))
        self.assertEqual([k for k, _, m in path if m is None], [194, 196, 198])
        self.assertEqual([(k, r) for k, r, m in path if m == 2],
                         [(170, 601), (180, 601), (190, 601)])
        path = list(trident.classes("00100", "00100", 300))
        self.assertEqual({m for _, _, m in path}, {0, 1})

    def test_refuse(self):
        with self.assertRaises(ValueError):
            trident.seek(lambda _: 0, 3)
        with self.assertRaises(ValueError):
            trident.configure(0, 8)
        with self.assertRaises(ValueError):
            trident.fixture(3, 1)

    @unittest.skipUnless(trident.EXE.is_file(), "make orbit_fast")
    def test_halt_mask(self):
        for m in range(3):
            r = trident.fixture(m, 4)
            self.assertEqual(r[1:], (1, 58, ("01", "00", "10")[m], 74-8*m,
                                     14030 if m == 2 else None))
            self.assertEqual(r[1:], trident.fixture(m, 4, backend="scalar")[1:])
        self.assertEqual(trident.configure(0, 4), trident.configure(1, 4))

    @unittest.skipUnless(trident.EXE.is_file(), "make orbit_fast")
    def test_all_masks(self):
        for rank, m, v in product((1, 2), range(3), range(8)):
            r = trident.fixture(m, v, rank)
            self.assertEqual(r.polarity, rank-1)
            self.assertEqual(r.alarm is not None, bool(v >> m & 1))


if __name__ == "__main__":
    unittest.main()
