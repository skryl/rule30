from pathlib import Path
import unittest

from research.watch_head_canal.solo_triple import watch_head_canal_solo_triple as triple


class TripleTests(unittest.TestCase):
    def test_truth_tables(self):
        self.assertEqual(set(triple.PROGRAMS), {
            (p, m) for p in (0, 1) for m in range(256) if triple.allowed(p, m)
        })
        self.assertEqual(len(triple.PROGRAMS), 32)
        self.assertEqual(len({m for p, m in triple.PROGRAMS}), 24)
        self.assertEqual({f for f in range(16)
                          if not any(triple.allowed(p, triple.expand(f)) for p in (0, 1))},
                         {6, 7, 8, 9})
        self.assertEqual(triple.expand(2), 0x54)
        self.assertEqual(triple.expand(4), 0xa8)

    def test_certificate(self):
        file = Path(__file__).resolve().parents[1]/"Rule30/WatchHeadCanalSoloTripleData.lean"
        self.assertIn(triple.certificate(), file.read_text())

    def test_input(self):
        with self.assertRaises(ValueError):
            triple.expand(16)
        with self.assertRaises(ValueError):
            triple.replay(1, 0x54, 0)
        with self.assertRaises(ValueError):
            triple.replay(0, 0x54, 8)

    @unittest.skipUnless(triple.EXE.is_file(), "make orbit_fast")
    def test_all(self):
        for p, m in triple.PROGRAMS:
            for i in range(8):
                a, b, c = i & 1, i >> 1 & 1, i >> 2 & 1
                _, pair, alarm = triple.replay(p, m, i)
                _, second, other = triple.replay(p, m, i, suffix="0110101"*179,
                                                  backend="scalar")
                self.assertEqual(pair, str(a)+str(a ^ (b | c)))
                self.assertEqual(pair, second)
                self.assertEqual(alarm is not None, bool(m >> i & 1))
                self.assertEqual(other is not None, bool(m >> i & 1))

    @unittest.skipUnless(triple.EXE.is_file(), "make orbit_fast")
    def test_pair(self):
        for p, m, chosen, first in ((0, 0x54, "01", 658), (1, 0xa8, "10", 655)):
            for i in range(8):
                _, pair, alarm = triple.replay(p, m, i)
                self.assertEqual(alarm, first if pair == chosen else None)


if __name__ == "__main__":
    unittest.main()
