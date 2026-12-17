import unittest
from pathlib import Path

from research.coupler.wicket.coupler_wicket import masks, mounted, replay, veto


class WicketTests(unittest.TestCase):
    def test_table(self):
        source = Path(__file__).resolve().parents[3]/"Rule30"/"CouplerWicket.lean"
        actual = [int(line.split("=>")[1], 16) for line in source.read_text().splitlines()
                  if line.startswith("  | ") and "=> 0x" in line]
        self.assertEqual(actual, list(masks()))

    def test_endpoints(self):
        for m, n, k in ((0, 0, 20), (7, 1, 4), (4375, 0, 191)):
            row = mounted(f"{m:b}"[::-1], n)
            t = 11*k+2*row.start+7
            self.assertEqual(replay(row, t+12)[1:], (k, t))
            self.assertEqual(replay(row, t-1)[1:], (k, None))
            self.assertTrue(veto(row, k))

    def test_nonzero_tail(self):
        row = mounted("1001110", 2, "011")
        self.assertEqual(replay(row, 300, "python")[1:], replay(row, 300)[1:])
