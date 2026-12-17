import unittest

from research.moving_reel.march_echo.moving_reel_march_echo import ARCHIVE, install, layer, replay, walk


class MarchEchoTest(unittest.TestCase):
    def test_common_rail(self):
        p = layer(bytearray())
        self.assertEqual(len(p), 764)
        self.assertEqual(layer(p)[:764], p)
        a = install(0, 1200)
        b = install(1, 1900)
        self.assertEqual([j for j in range(-1200, 24) if a[j] != b[j]], [11])

    def test_depth(self):
        d = ARCHIVE[0] ^ ARCHIVE[1]
        self.assertEqual(d & -d, 1 << 137)
        x, y = [list(walk(z)) for z in ARCHIVE]
        self.assertEqual([(u & 1, bool(u)) for u in x[:-1]], [(u & 1, bool(u)) for u in y[:-1]])
        self.assertEqual((x[-1] & 1, y[-1] & 1), (0, 1))

    def test_reload(self):
        self.assertEqual(replay(1, 2).ports, "11")
        self.assertEqual(replay(0, 2).ports, "00")

    def test_deep_change(self):
        self.assertEqual(replay(1, 3, edit=0).ports, "100")
        self.assertEqual(replay(0, 3, edit=1).ports, "001")
