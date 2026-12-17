from unittest import TestCase

from research.queue_dial.braid.queue_dial_braid import board, expand, masks, replay, source


class DialBraidTest(TestCase):
    def test_equal_passes(self):
        for n, (length, count) in enumerate(((8, 10), (26, 36), (74, 110), (182, 292), (410, 702))):
            dates = set()
            for x in (0, 1):
                for y in (0, 1):
                    w, k, times = source(n, x, y)
                    self.assertEqual((len(w), k), (length, count))
                    if x != y:
                        self.assertEqual([t.bit_length() for t in times], [k+4, k+4, k+5])
                        dates.add(times[2])
            self.assertEqual(len(dates), 2)

    def test_physical(self):
        for x in (0, 1):
            for y in (0, 1):
                self.assertEqual([board(x, y)[i] for i in (1, 2, 3, 4)], [0, x, y, 1])
            self.assertEqual(replay(x, x)[1], [None]*3)
            self.assertEqual(replay(x, 1-x)[1], [t+12*x for t in (10605, 13677, 19821)])
            self.assertEqual(replay(x, 1-x, flip=True)[1], [None]*3)
            self.assertEqual([i for i, _ in masks(x)], [1, 1, 0])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            expand("11")
        with self.assertRaises(ValueError):
            source(-1, 0, 1)
        with self.assertRaises(ValueError):
            replay(1, 1, flip=True)
