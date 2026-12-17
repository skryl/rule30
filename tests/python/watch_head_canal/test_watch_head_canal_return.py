"""The same packet, all thirteen phases and independently varied exteriors."""
import unittest

from research.watch_head_canal.study_return.watch_head_canal_return import replay, signature


class ReturnTests(unittest.TestCase):
    def test_phase(self):
        for n in range(14):
            with self.subTest(stations=n):
                name, path = replay(n)
                self.assertEqual(path[0].receiver_phase, (11+n) % 13)
                self.assertEqual(path[-1].receiver_phase, 11)
                self.assertEqual(path[-1].site, 0)
                self.assertEqual({r.predicted_break for r in path}, {1169+129*n})

    def test_suffix(self):
        for n, z in [(0, 1), (7, 0x1a1), (13, 2**257-1), (31, 0xf831740001)]:
            self.assertEqual(replay(n, suffix=z)[1], replay(n)[1])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            signature(-1)
        with self.assertRaises(ValueError):
            replay(-1)
