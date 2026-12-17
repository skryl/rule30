import unittest

from research.moving_reel.march_cache.moving_reel_march_cache import install, replay


class MarchCacheTest(unittest.TestCase):
    def test_common_tape(self):
        for loop in (False, True):
            a, b = (install(1, 1, v, 2, loop=loop, full=not loop) for v in (0, 1))
            self.assertEqual([j for j in range(a.start, 13) if a[j] != b[j]], [12])

    def test_full(self):
        self.assertEqual(replay(0, 0, 1, 0, full=True).ports, "1")
        self.assertEqual(replay(2, 1, 0, 3, full=True).ports, "0101")
        self.assertEqual(replay(3, 0, 1, 2, full=True).ports, "111")

    def test_delayed_return(self):
        for k in (0, 1, 2, 7, 31):
            self.assertEqual(replay(k, 1, 1, 4, loop=True, east="1011000"*7).ports, "10101")

    def test_intervention(self):
        for j in range(5):
            self.assertEqual(replay(4, 1, 0, 4, loop=True, edit=(1, j)).ports, "01101")
            self.assertEqual(replay(4, 0, 1, 3, edit=(0, j)).ports, "1000")

    def test_python(self):
        self.assertEqual(replay(1, 0, 0, 2, "python", edit=(1, 1)).ports, "001")
