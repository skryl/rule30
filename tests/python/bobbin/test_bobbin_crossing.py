"""Check the 38-cell Rule 30 prefix, the queue dates and the fixed 011 alarm."""

import unittest

from research.bobbin.crossing.bobbin_crossing import (
    ALARM, BIRTH, FIRST, HEADER, OPEN, PERIOD, RETURN, WIDTH,
    initial, launch, replay, stage, step, walk,
)


class Crossing(unittest.TestCase):
    def test_two_literals(self):
        for a in (0, 1):
            for b in (0, 1):
                x = initial(a, b)
                self.assertEqual(x >> 18, HEADER)
                q = walk(x, OPEN)
                self.assertEqual(q, stage(a, b))
                self.assertEqual(q ^ stage(1, 1), ((1 - a) << 4) + ((1 - b) << 6))
                self.assertEqual(walk(q, PERIOD // 2), q ^ 1)
                self.assertEqual(walk(q, PERIOD), q)
                for off, u, v, w, out in (
                    (39, 1, a, b, 1 - (a | b)),
                    (153, a, a & (1 - b), 0, a & b),
                ):
                    y = walk(q, off)
                    self.assertEqual(y & 7, u + 2 * v + 4 * w)
                    self.assertEqual(step(y) & 1, out)
                    self.assertEqual(step(walk(y, PERIOD // 2)) & 1, 1 - out)

    def test_ordinary(self):
        for a, b, stop, tick in ((0, 0, 3, 5376), (0, 1, 14, 20965632), (1, 0, 9, 649984)):
            t, q = launch(a, b, stop)
            self.assertEqual((t, q.bits), (tick, ""))
            self.assertTrue(launch(a, b, stop - 1)[1].bits)
            self.assertLess(tick, FIRST)
            self.assertEqual(replay(a, b).first, FIRST)
        for b in (0, 1):
            r = replay(1, b)
            self.assertEqual(launch(1, b, 1)[0], BIRTH)
            self.assertEqual(r.head_time, RETURN if b else 135936)
            self.assertEqual((r.birth, r.head), (b, b))
        self.assertIsNone(replay(1, 1).first)

    def test_counterfactual(self):
        for n in (0, 7, 10**8):
            due = FIRST + PERIOD * n
            actual = replay(1, 1, n)
            self.assertEqual(len(actual.words), WIDTH)
            self.assertEqual(actual.words[-1], 7)
            for t in (0, BIRTH, BIRTH + 1, RETURN - 1, RETURN, RETURN + 1, due - 1, due):
                edited = replay(1, 1, n, t)
                self.assertEqual(edited.words[:-1], actual.words[:-1])
                self.assertEqual(edited.words[-1], ALARM)
                self.assertEqual(edited.first, due)
                self.assertEqual(edited.birth, int(t > BIRTH))
                self.assertEqual(edited.head, int(t > RETURN))
            self.assertIsNone(replay(1, 0, n, BIRTH).first)

    def test_range(self):
        for n, t in ((-1, 0), (0, -1), (1, FIRST + PERIOD + 1)):
            with self.assertRaises(ValueError):
                replay(1, 1, n, t)


if __name__ == "__main__":
    unittest.main()
