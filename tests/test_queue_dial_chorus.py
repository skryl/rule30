from unittest import TestCase

from research.queue_dial.chorus.queue_dial_chorus import FLAG, IDLE, channel, replay, source, stock, window


class DialChorusTest(TestCase):
    def test_generated(self):
        for n in range(1, 6):
            for v in range(1 << n):
                label = f"{v:0{n}b}"
                self.assertNotIn(FLAG, stock(label))
                z = label.count("0")
                self.assertEqual(source(label), 4*(6*z+32*(n-z)))

    def test_common_window(self):
        for n in range(1, 10):
            for v in range(1 << n):
                for d in (0, 1, 7, 41):
                    a, width = window(n, d)
                    i, j, token, r, left = channel(f"{v:0{n}b}", d)
                    self.assertEqual((i, j), (4*a+1, 4*a+194))
                    self.assertEqual(token, FLAG if v else IDLE)
                    self.assertGreaterEqual(left, width)
                    self.assertGreater(r, n+d)

    def test_gates(self):
        for g in (1, 2, 3, 4, 5, 17, 32):
            self.assertEqual(replay(g)[1], ((None, None), (330, 331)))

    def test_bounds(self):
        for b in ("", "2"):
            with self.assertRaises(ValueError):
                channel(b)
        with self.assertRaises(ValueError):
            channel("1", -1)
