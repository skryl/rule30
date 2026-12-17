import unittest

from research.two_feedback.quad.two_feedback_quad_board import seed, replay


class QuadBoardTest(unittest.TestCase):
    def test_both_even_residues(self):
        for x, h in ((0, 0), (2, 0), (2, 2)):
            tick = 13*(10+98*(max(x, h)+1))+4
            for b in (0, 1):
                row = seed(x, h, b)
                for edit in [None, *range(x)]:
                    run = replay(row, edit)
                    low = 2*b
                    for n in range(x+1):
                        self.assertEqual(run.register[n], low)
                        if n < x:
                            self.assertEqual(run.flags[n], n >= h and low == 0)
                            low = (low if n < h else (low-1) % 4) ^ (2*(n == edit))
                    self.assertEqual(run.hits, () if low else (tick,))
