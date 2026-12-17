from unittest import TestCase

from research.queue_dial.ladder.queue_dial_ladder import anchor_tap, replay, source, timing


class DialLadderTest(TestCase):
    def test_full_rounds(self):
        self.assertEqual(source(0, 0), ("0000010010", 12, 42429))
        self.assertEqual(source(0, 1), ("0100010010", 12, 50617))
        for n, k in enumerate((12, 34, 80, 174, 364, 746, 1512)):
            for b in (0, 1):
                w, j, e = source(n, b)
                self.assertEqual((j, int(w[1]), e % 2), (k, b, 1))
            strides, ticks = timing(n)
            self.assertNotEqual(strides[0], strides[1])
            self.assertEqual(ticks % (128 << (k+701)), 0)

    def test_depth_one(self):
        self.assertEqual(anchor_tap(), -18)
        for backend in ("python", "auto"):
            for b in (0, 1):
                self.assertEqual(replay(b, backend)[1], None if b else 72)
                self.assertEqual(replay(b, backend, flip=True)[1], 72 if b else None)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            source(-1, 0)
        with self.assertRaises(ValueError):
            source(0, 2)
        with self.assertRaises(ValueError):
            replay(3)
