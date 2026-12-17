import unittest

from research.double_tape_pent.rewrite.double_tape_pent_rewrite import Pass
from research.double_tape_pent.rewrite_report.double_tape_pent_rewrite_report import patch
from research.double_tape.three_report.double_tape_three_report import WEST, cut


class RewriteReportTest(unittest.TestCase):
    def test_edited_gap_and_fixed_stock(self):
        ops = Pass(142, 1), Pass(486, 0, (140453,)*10)
        report = patch(ops, 0)
        self.assertEqual(report.row.start, cut(report.erase))
        self.assertEqual(report.row.left, WEST)
        self.assertEqual(report.hits(), [])
        for tick, p in zip(report.ticks, ops):
            self.assertEqual(report.hits(flip=(tick+p.date, p.site)), [report.date])
        other = patch(ops, 4)
        self.assertEqual(other.hits(), [report.date])
        self.assertEqual(other.row.data[:-46], report.row.data[:-46])

    def test_limits(self):
        for op in (Pass(141, 0), Pass(487, 0, (140453,)*10)):
            with self.assertRaises(ValueError):
                patch([op], 1)
        report = patch([], 0, full=False)
        self.assertEqual(report.hits(), [6566])


if __name__ == "__main__":
    unittest.main()
