import unittest

from research.two.quick.two_quick import replay, seed, tape
from research.two.quick_sparse.two_quick_sparse import pair_witness, scan, short_gaps, triple


class SparseTest(unittest.TestCase):
    def test_early_stationary_four_and_both_columns(self):
        for x, y in ((0, 0), (0, 1), (1, 0), (2, 1), (3, 5)):
            row = seed(x, y)
            for edit in (None, 0, len(tape(x, y))-2):
                trace = replay(row, edit)
                one, two, corner, four = scan(trace.rows)
                self.assertEqual(one, tuple(t+23 for t in trace.alarms))
                self.assertEqual(two, tuple(t+8 for t in trace.alarms))
                self.assertEqual(corner, trace.alarms)
                self.assertEqual(four, tuple(t-1 for t in trace.alarms))

    def test_no_two_samples(self):
        trace = replay(seed(0, 1), extra=4)
        self.assertFalse(trace.alarms)
        self.assertTrue(pair_witness(trace.rows))

    def test_minimal_three_sample_spans(self):
        rows = replay(seed(0, 1), extra=4).rows
        self.assertEqual(tuple(short_gaps(rows, 2, 25)), ())
        self.assertEqual(tuple(short_gaps(rows, 1, 22)), ((2, 11, 7), (8, 17, 7), (7, 21, 7)))
        self.assertIn((5, 22, 7), short_gaps(rows, 1, 23))
        self.assertIn((17, 25, 0), short_gaps(rows, 2, 26))

    def test_streaming(self):
        self.assertEqual(tuple(triple(iter("10101"), 2, 4, "1")), (4,))
        self.assertEqual(tuple(triple(iter("0000"), 1, 2, "0")), (2, 3))
        with self.assertRaises(ValueError):
            tuple(triple(iter("101"), 1, 1, "0"))


if __name__ == "__main__":
    unittest.main()
