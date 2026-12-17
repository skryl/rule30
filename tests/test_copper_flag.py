from unittest import TestCase

from research.copper.flag.copper_flag import RAW, TAP, placement, plate, replay, source


class TestCopperFlag(TestCase):
    def test_same_strobe_after_copies(self):
        for n in (0, 1, 2, 7, 33, 120):
            x, k, e, t = source(n, 0)
            y, j, f, u = source(n, 1)
            self.assertEqual((k, e, t), (j, f, u))
            self.assertEqual(k, 14*n+22)
            self.assertEqual(y, x + "1" + "0"*(7*n+3))
            self.assertEqual(t % (128 << (k+701)), 0)
        self.assertEqual(source(0, 0)[2], 196607861)

    def test_header_alignment(self):
        self.assertEqual(placement(TAP), (50, 128))
        for tap in range(-500, 0):
            off, lag = placement(tap)
            self.assertTrue(30 <= off <= 285)
            self.assertNotEqual(off % 41, 0)
            self.assertEqual(lag % 128, 0)
            self.assertEqual(tap-off+lag, 31)
        self.assertEqual(int(RAW[::-1], 2), 0x1bc40)
        x, y = plate(0), plate(1)
        self.assertEqual([i for i in range(-510, 108) if x[i] != y[i]], [31])

    def test_unmodified_and_diagnostic(self):
        for backend in ("python", "auto"):
            for bit in (0, 1):
                self.assertEqual(replay(bit, backend)[1], None if bit else 72)
                self.assertEqual(replay(bit, backend, flip=True)[1], 72 if bit else None)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            source(-1, 0)
        with self.assertRaises(ValueError):
            source(0, 2)
        with self.assertRaises(ValueError):
            plate(-1)
