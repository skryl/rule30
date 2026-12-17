import unittest

from research.two_feedback.full.two_feedback_full import replay, seed


class FullTest(unittest.TestCase):
    def test_transfer_and_pulse(self):
        for x, h in ((0, 0), (1, 2), (2, 1), (2, 2)):
            for b in (0, 1):
                row = seed(x, h, b)
                turns = 12+88*(max(x, h)+1)
                self.assertEqual((row.start, len(row.data)), (-66*turns, 72*turns+102))
                self.assertEqual(row.data[:-102], seed(x, h, 1-b).data[:-102])
                for edit in [None, *range(x)]:
                    trace = replay(row, edit)
                    self.assertEqual(trace.x_zero, (0,)*x+(1,))
                    low = b
                    for n in range(x+1):
                        self.assertEqual(trace.high_zero[n], n >= h)
                        self.assertEqual(trace.register[n], low)
                        if n < x:
                            flag = n >= h and not low
                            self.assertEqual(trace.flags[n], flag)
                            low = (low if n < h else 1-low) ^ (n == edit)
                    hit = h <= x and not low
                    self.assertEqual(trace.hits, (13*turns+4,) if hit else ())
