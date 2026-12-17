"""Independent source, per-site installation and every-tick replay checks."""
import unittest

from research.compass_bell.crest_grid_series import compass_bell_crest_grid_series as s
from research.general.orbits.orbits import EXE


class SeriesTest(unittest.TestCase):
    def test_three_candidates(self):
        for n, mask, first in ((3, "111", 0), (3, "011", 1), (3, "001", 2),
                               (3, "000", None), (1, "011", None)):
            tape = s.seed(2, n, mask)
            self.assertEqual(s.read(tape), (2, n, [i if x == "1" else 3
                                                    for i, x in enumerate(mask+"1")]))
            count = s.command(2, 3)+36
            j = next((j for j, (v, _) in enumerate(s.pace.heads(tape, count))
                      if j % 36 == s.pace.MARK and v == "1"), None)
            self.assertEqual(j, None if first is None else s.command(2, first))

    def test_one_cell(self):
        masks = ("111", "011", "001", "000")
        rows = [s.encode(s.seed(2, 3, mask)) for mask in masks]
        for k, (x, y) in enumerate(zip(rows, rows[1:])):
            self.assertEqual((x.left, x.right, x.start), (y.left, y.right, y.start))
            site = 533*s.port(2, k)+61
            self.assertNotEqual(x[site], y[site])
            self.assertEqual(x.data[:site-1]+x.data[site:], y.data[:site-1]+y.data[site:])

    def test_local_noise(self):
        self.assertEqual(s.noise(2), (10, 722))

    @unittest.skipUnless(EXE.is_file(), "requires orbit_fast for extended replay")
    def test_every_tick(self):
        r = s.replay(1, 1, "1")
        self.assertEqual((r.mark, r.trace, r.visits), (24783, 322190, 689))
