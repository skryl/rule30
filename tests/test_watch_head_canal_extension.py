import unittest

from research.watch_head_canal.extension.watch_head_canal_extension import extent, install, replay


class ExtensionTests(unittest.TestCase):
    def test_before_and_after(self):
        self.assertEqual(replay(128)[1:], (5694, 2, 19486))
        self.assertEqual(replay(128, False)[1:], (5694, 2, None))
        front = list(extent(128))
        self.assertEqual([front[u] for u in (0, 32, 64, 96, 128)],
                         [4810, 5056, 5302, 5548, 5797])
        for u, last in enumerate(front):
            self.assertGreaterEqual(last, 41*(u+5))

    def test_more_stations(self):
        for m in (0, 1, 3, 5):
            t = 41*m+42
            self.assertEqual(replay(t)[1:], (40*t+574, m, 130*t+2846))

    def test_bad_duration(self):
        with self.assertRaises(ValueError):
            install(-1, True)
        with self.assertRaises(ValueError):
            replay(41)
