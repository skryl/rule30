"""The delimiter is read continuously, without consulting a return clock."""
import unittest

from research.double_tape.quad.double_tape_quad import Loop, _mode, _read, table
from research.double_tape.quad_report.double_tape_quad_report import KEYS, LIMIT, WIDTH, detector, patch
from research.double_tape.three_report.double_tape_three_report import WEST, cut
from research.general.orbits.orbits import sample
from research.watch_head.fork.watch_head_fork import PRELOAD


class TestReport(unittest.TestCase):
    def test_parameters(self):
        self.assertEqual((WIDTH, LIMIT), (9698, 9292))
        self.assertEqual(KEYS, (1,)+(0,)*23)
        self.assertEqual(len(WEST), 101)
        for q in (4, -1, 0.0):
            with self.assertRaises(ValueError):
                patch([], q)
        with self.assertRaises(ValueError):
            patch([Loop((140453,)*82, (0,)*5)], 0)
        with self.assertRaises(ValueError):
            patch([0], 0)

    @unittest.skipUnless(PRELOAD.exists(), "large physical inversions need preload_fast")
    def test_all_headers(self):
        word = detector()
        self.assertEqual(len(word), WIDTH)
        self.assertEqual(word[-2:], "01")
        a = patch([], 0)
        self.assertEqual(a.date, 3330)
        self.assertEqual(a.erase, 13026)
        self.assertEqual(a.hits(), [3330])
        self.assertEqual(a.hits(3329), [])
        self.assertEqual(a.hits(3330), [3330])
        self.assertEqual(a.hits(flip=(0, -2)), [])
        for q in range(4):
            b = patch([], q)
            self.assertEqual((b.row.left, b.row.start, b.row.right), (WEST, cut(b.erase), "0"))
            self.assertEqual(a.row.data[:-35], b.row.data[:-35])
            self.assertEqual(b.row.start+len(b.row.data), 33)
            self.assertEqual(b.hits(), [] if q else [b.date])
            _, reads = sample(b.row, [(b.date, -WIDTH, WIDTH)], "auto")
            self.assertEqual(reads[0] == word, q == 0)
        with self.assertRaises(ValueError):
            a.hits(flip=(0, 50000))

    @unittest.skipUnless(PRELOAD.exists(), "large physical inversions need preload_fast")
    def test_intermediate_zero(self):
        script = [table((1, 2, 3, 0)), table((1, 0, 2, 3))]
        for q in range(4):
            a = patch(script, q)
            self.assertEqual(a.date, 9990)
            self.assertEqual(a.ticks, (0, 3330, 6660))
            last = (1, 0, 2, 3)[(q+1) % 4]
            sequence = (q, (q+1) % 4, last)
            _, records = sample(a.row, [c for t in a.ticks for c in _mode(t)], "auto")
            stream = iter(records)
            self.assertEqual(tuple(_read(stream)[0] for _ in a.ticks), sequence)
            self.assertEqual(a.hits(), [] if last else [9990])
            b = patch(script, q, full=False)
            self.assertEqual(b.hits(), a.hits(a.date))
            self.assertTrue(a.row.data.endswith(b.row.data))
            with self.assertRaises(ValueError):
                b.hits(b.date+1)

    @unittest.skipUnless(PRELOAD.exists(), "large physical inversions need preload_fast")
    def test_full_length(self):
        # Repeating the 5-cycle 81 times sends state 0's packet 3 to packet 4.
        op = Loop((140453,)*81, (3, 2, 1, 3, 0))
        a = patch([op], 0)
        b = patch([op], 1)
        self.assertEqual(a.ticks, (0, 9243))
        self.assertEqual((a.hits(), b.hits()), ([12573], []))
