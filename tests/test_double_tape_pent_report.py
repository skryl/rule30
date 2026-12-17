"""Check the same spatial detector against ordinary and changed five-state runs."""
import unittest

from research.double_tape_pent.overview.double_tape_pent import Loop, _mode, _read, literal, table
from research.double_tape_pent.report.double_tape_pent_report import patch
from research.double_tape.quad.double_tape_quad import table as quad_table
from research.double_tape.quad_report.double_tape_quad_report import WIDTH, detector
from research.double_tape.three_report.double_tape_three_report import WEST, cut
from research.general.orbits.orbits import sample
from research.watch_head.fork.watch_head_fork import PRELOAD


class PentTerminal(unittest.TestCase):
    def test_invalid(self):
        with self.assertRaises(ValueError):
            patch([], 5)
        with self.assertRaises(ValueError):
            patch([quad_table(range(4))], 0)
        with self.assertRaises(ValueError):
            patch([Loop((140453,)*48)], 0)

    @unittest.skipUnless(PRELOAD.exists(), "large physical inversions need preload_fast")
    def test_site(self):
        for bit in (0, 1):
            a = patch([literal(bit)], 0)
            self.assertEqual(a.ticks, (0, 6201))
            self.assertEqual(a.date, 12767)
            self.assertEqual(a.hits(), [a.date] if bit else [])
            self.assertEqual(a.hits(flip=(533, -249)), [] if bit else [a.date])
            _, raw = sample(a.row, [(533, -249, 1), (a.date, -WIDTH, WIDTH)], "auto")
            self.assertEqual(raw[0], str(bit))
            self.assertEqual(raw[1] == detector(), bool(bit))

    @unittest.skipUnless(PRELOAD.exists(), "large physical inversions need preload_fast")
    def test_maps(self):
        f = (3, 0, 1, 4, 2)
        program = [table(f)]
        for q in range(5):
            a = patch(program, q)
            self.assertEqual((a.row.left, a.row.start, a.row.right), (WEST, cut(a.erase), "0"))
            self.assertEqual(a.row.start+len(a.row.data), 44)
            self.assertEqual(a.hits(), [13132] if f[q] == 0 else [])
            _, words = sample(a.row, _mode(6566), "auto")
            self.assertEqual(_read(iter(words))[0], f[q])
        self.assertEqual(patch(program, 4).row.data[:-46], patch(program, 0).row.data[:-46])

    @unittest.skipUnless(PRELOAD.exists(), "large physical inversions need preload_fast")
    def test_longest(self):
        # Packet 0 advances 47 places to 2, which decodes as state 0.
        a = patch([Loop((140453,)*47)], 0, full=False)
        self.assertEqual(a.ticks, (0, 9267))
        self.assertEqual(a.hits(), [15833])
