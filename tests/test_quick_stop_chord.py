import unittest
from subprocess import run

from research.general.orbits.orbits import EXE
from research.quick_stop.chord.quick_stop_chord import ROOT, board, replay


class ChoiceTests(unittest.TestCase):
    def test_plate(self):
        for n, latest in ((63, 10350), (67, 11098)):
            b = board(n)
            dates = [c.date for c in b.choices]
            self.assertEqual((dates[0], dates[-1]), (32, latest))
            self.assertEqual(dates, sorted(set(dates)))
            for i, c in enumerate(b.choices):
                self.assertEqual(b.initial() ^ b.initial(i), 1 << (c.site-1))
                self.assertGreaterEqual(c.site, 21)
                self.assertLessEqual(c.misses, b.settle)
                self.assertIn(c.delay, (2, 3))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            board(64)
        for i in (-1, 67):
            with self.assertRaises(ValueError):
                board().initial(i)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast")
    def test_orbits(self):
        for n in (63, 67):
            a = replay(n)
            self.assertIsNone(a.stop)
            for i, c in enumerate(board(n).choices):
                with self.subTest(board=n, index=i):
                    result = replay(n, i)
                    self.assertEqual(result.through, a.through)
                    self.assertEqual(result.reports, (c.date-1, c.date, c.date+3))

    @unittest.skipUnless((ROOT/"chord_search").is_file(), "make chord_search")
    def test_greedy(self):
        def first(arg):
            out = run([ROOT/"chord_search", arg, "1"], text=True,
                      check=True, capture_output=True).stdout.splitlines()
            self.assertEqual(out[-1], "end 48")
            return out[1:]
        self.assertEqual(first("auto"), first("scalar"))
