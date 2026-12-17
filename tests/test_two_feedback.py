import unittest

from research.two_feedback.overview.two_feedback import replay, seed


class FeedbackTest(unittest.TestCase):
    def test_visits(self):
        for x, h in ((0, 3), (2, 4), (5, 1), (3, 0)):
            for b in (0, 1):
                visits = list(replay(seed(x, h, b), x))
                self.assertEqual(len(visits), x+1)
                y = h+b
                for n, v in enumerate(visits):
                    high = max(h-n, 0)
                    self.assertEqual((v.x_positive, v.x_zero, v.h_zero, v.low),
                                     (x > n, x == n, high == 0, y-high))
                    if n < x:
                        self.assertEqual(v.y_zero, y == 0)
                        self.assertEqual(v.residual, max(y-1, 0)-max(high-1, 0))
                        self.assertEqual(v.written, v.residual ^ v.y_zero)
                        y = y-1 if y else 1

    def test_single_decision(self):
        for b in (0, 1):
            row = seed(5, 1, b)
            expected = list(replay(row, 5))
            for edit in range(5):
                for i, v in enumerate(replay(row, 5, edit)):
                    self.assertEqual(v.low, expected[i].low ^ (i > edit))
                    self.assertEqual(v.h_zero, expected[i].h_zero)
                    self.assertEqual(v.x_zero, expected[i].x_zero)
