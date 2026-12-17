import unittest

from research.two_feedback.quad.two_feedback_quad import replay, seed


class QuadTest(unittest.TestCase):
    def test_level_and_feedback(self):
        for x, h in ((0, 0), (1, 2), (6, 1)):
            for b in (0, 1):
                row = seed(x, h, b)
                original = list(replay(row, x))
                y = h+2*b
                for n, visit in enumerate(original):
                    self.assertEqual(visit.level, y-max(h-n, 0))
                    self.assertEqual(visit.h_zero, n >= h)
                    self.assertEqual(visit.x_positive, n < x)
                    if n < x:
                        self.assertEqual(visit.flag, y == 0)
                        y = y-1 if y else 3
                for edit in range(x):
                    copy = list(replay(row, x, edit))
                    for i in range(x):
                        self.assertEqual(copy[i+1].level, original[i+1].level ^ (2*(i >= edit)))
                        high = copy[i].residual ^ copy[i].flag ^ (i == edit)
                        self.assertEqual(copy[i+1].level, 2*high+copy[i].next_low)
