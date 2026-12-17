import unittest

from research.two_feedback.parity.two_feedback_parity import replay, seed


class ParityTest(unittest.TestCase):
    def test_all_decisions(self):
        for x in range(6):
            for b in (0, 1):
                row = seed(x, b)
                self.assertEqual((row.start, len(row.data), row.left, row.right),
                                 (-2904*x, 3168*x+102, "10", "0"))
                for edit in [None, *range(x)]:
                    run = replay(row, x, edit)
                    bits = tuple(b ^ (n & 1) ^ (edit is not None and n > edit)
                                 for n in range(x+1))
                    self.assertEqual(run.register, bits)
                    self.assertEqual(run.decisions, bits[1:] + (1-bits[-1],))
                    self.assertEqual(run.hits, () if bits[-1] else (572*x+4,))
