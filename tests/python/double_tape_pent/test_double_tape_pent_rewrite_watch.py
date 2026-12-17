import unittest

from research.double_tape_pent.rewrite.double_tape_pent_rewrite import Pass
from research.double_tape_pent.rewrite_watch.double_tape_pent_rewrite_watch import minimum, patch, wait
from research.double_tape.three_report.double_tape_three_report import WEST, cut
from research.general.orbits.orbits import sample


class RewriteWatchTest(unittest.TestCase):
    def test_every_opening_and_flip(self):
        program = (Pass(0, 1), Pass(91, 1), Pass(12, 0))
        x = patch(program, 0, left="101", right="11011")
        y = patch(program, 1, left="101", right="11011")
        a, b, c, d = x.ticks
        self.assertEqual(x.hits(), [a, c, d])
        self.assertEqual(y.hits(), [b])
        self.assertEqual([j for j in range(x.row.start, 40)
                          if x.row[j] != y.row[j]], [-2])
        windows = [(t+wait(x.m)+p.date, p.site, 1)
                   for t, p in zip(x.ticks, program)]
        self.assertEqual(tuple(sample(x.row, windows)[1]), ("1", "0", "0"))
        self.assertEqual(x.hits(flip=windows[1][:2]), [a])
        self.assertEqual(y.hits(flip=windows[0][:2]), [c, d])

    def test_full(self):
        program = (Pass(111, 0), Pass(230, 1, (140453,)*5))
        x = patch(program, 1, full=True)
        self.assertEqual(x.row.left, WEST)
        self.assertEqual(x.row.start, cut(x.erase))
        self.assertEqual(x.hits(), [x.ticks[-1]])
        p = program[0]
        self.assertEqual(x.hits(flip=(wait(x.m)+p.date, p.site)), [x.ticks[1]])

    def test_empty_and_limit(self):
        self.assertEqual(patch([], 0, full=True).hits(), [0])
        self.assertEqual(patch([], 1, full=True).hits(), [])
        p = (Pass(0, 0),)
        with self.assertRaises(ValueError):
            patch(p, 0, minimum(p)-1)


if __name__ == "__main__":
    unittest.main()
