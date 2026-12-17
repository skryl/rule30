import unittest

from research.queue_dial.depth.queue_dial_depth import HEADER, plan, replay, short_row, stream, verify_dates


class Depth(unittest.TestCase):
    def test_times(self):
        self.assertEqual(verify_dates(stream(0, 0)), (292, 58, 668))
        self.assertEqual(verify_dates(stream(0, 1)), (3892, 778, None))
        self.assertEqual(verify_dates(stream(1, 1)), (7492, 1498, 17988))

    def test_two_widths(self):
        for i, j in ((0, 1), (1, 2)):
            left = plan(stream(i, j))
            right = plan(stream(j, i))
            self.assertEqual((left.period, left.delay, left.cut),
                             (right.period, right.delay, right.cut))
            self.assertEqual(left.delay % left.period, 0)
            self.assertEqual((left.left, left.right), (right.right, right.left))
            self.assertNotEqual(left.tape, right.tape)

    def test_literal(self):
        p, row = short_row(stream(1, 0))
        self.assertEqual(row.start, 9)
        self.assertEqual(21, len(HEADER))
        self.assertEqual(row.data[p.cut-p.delay-9:], HEADER+p.tape)

    def test_receiver(self):
        self.assertEqual(replay(0, 0)[2], (11061, None))
        self.assertEqual(replay(0, 1)[2], (None, 11061))
        self.assertEqual(replay(1, 0)[2], (None, 11061))
        self.assertEqual(replay(1, 1)[2], (17925, None))
