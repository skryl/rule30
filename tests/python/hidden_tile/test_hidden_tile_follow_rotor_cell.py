"""The data pin controls a raw write and the later alarm on either encoding."""

from itertools import product
from pathlib import Path
import unittest

from research import REPO_ROOT
from research.general.orbits.orbits import EXE, sample
from research.hidden_tile.follow.hidden_tile_follow_rotor_cell import install, level, replay
from research.hidden_tile.follow.hidden_tile_follow_rotor_cell_proof import lean


class Cell(unittest.TestCase):
    def test_certificate(self):
        self.assertEqual(lean(), Path(REPO_ROOT, "Rule30", "HiddenFollowRotorCellCheck.lean").read_text())

    def test_separation(self):
        for d in (0, 1):
            row = install("0", "1", d)
            other = install("1", "1", d)
            alt = install("0", "1", 1-d)
            self.assertEqual(row.data[:837], other.data[:837])
            self.assertEqual(row.data[837:], alt.data[837:])
            self.assertEqual((row.left, row.right), (alt.left, alt.right))
            self.assertEqual(level(d)[30] >> 345 & 1, 1)
            self.assertEqual(level(d)[23] >> 472 & 1, d)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_continuous(self):
        for d in (0, 1):
            self.assertIsNone(replay("101", "010", d)[1])
            rows = install("101", "010", d)
            windows = [(34*n+r, 34*n+r+j, 1) for n in range(2000)
                       for r, j in ((6, 345), (33, 472))]
            _, pins = sample(rows, windows)
            self.assertEqual(pins, ["1", str(d)]*2000)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_stored_at_and_after_alarm(self):
        for d in (0, 1):
            row = install("101", "011", d)
            windows = [(55052+1776*i, -1741-612*i, 1) for i in range(12)]
            self.assertEqual(sample(row, windows)[1], [str(d)]*12)
            self.assertEqual(sample(row, windows, flip=windows[4][:2])[1],
                             [str(d)]*5+[str(1-d)]*7)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_late_transfer(self):
        for d, k in product((0, 1), (0, 2, 5)):
            f, g = "1"*(k+1), "0"*k+"1"
            t = 6323+3060*k
            _, actual, trials = replay(f, g, d, diagnostic=True)
            date = 31172+11940*k
            self.assertEqual(actual, (t, str(d), str(1-d), (date, str(d))))
            self.assertEqual(trials, tuple((str(u), str(1-u), str(a), (date, str(1-a)))
                                          for u, a in product((0, 1), repeat=2)))


if __name__ == "__main__":
    unittest.main()
