import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.drum.mirror_stream.drum_mirror_stream import strip
from research.drum.pitch_duplex.drum_pitch_duplex import calendar, commands, install, replay, stock
from research.general.orbits.orbits import EXE


class PitchDuplexTests(unittest.TestCase):
    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_independent_overlapping_paths(self):
        for a, b in product((0, 1), repeat=2):
            _, blocks, trace, trials = replay(2, 2, a, b)
            self.assertEqual((blocks, trials), (2040, 2))
            self.assertEqual(trace, [(0, a), (1, b), (6, a), (51, b)])

    def test_rewind(self):
        expected = strip(commands(2, 2, 0)+commands(2, 2, 1))
        self.assertEqual(stock(2, 2, 2, "auto"), expected)
        self.assertEqual(stock(2, 2, 2, "python"), expected)

    def test_controls_are_shared(self):
        rows = [install(2, 2, a, b, 2) for a, b in product((0, 1), repeat=2)]
        for row, want in zip(rows, [[], [5, 7], [-1], [-1, 5, 7]]):
            self.assertEqual([i for i in range(row.start, 8) if rows[0][i] != row[i]], want)

    def test_reference_and_exteriors(self):
        short = dict(slots=3)
        self.assertEqual(replay(2, 2, 0, 1, **short)[1:],
                         replay(2, 2, 0, 1, "python", "101", "11001", **short)[1:])

    def test_calendar(self):
        for size in (2, 3, 6, 11):
            for n in (0, 1, 2, 12, 51):
                for j in range(300):
                    active, r = calendar(size, n, j)
                    if active:
                        h = 9 if r else 4
                        dest = 20*size*j+h+n
                        self.assertEqual(calendar(size, n, dest), (True, r))
                    if j >= 20*size+n+9:
                        self.assertEqual(calendar(size, n, j), calendar(size, n, j+20))

    def test_reject_invalid(self):
        for args in ((1, 0, 0, 0, 1), (2, -1, 0, 1, 2), (2, 2, 0, 2, 1), (2, 2, 1, 0, 0)):
            with self.assertRaises(ValueError):
                install(*args)
