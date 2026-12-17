"""Independent replay of the reflecting auxiliary wires."""
import unittest
from collections import Counter

from research.general.orbits.orbits import EXE
from research.penta.fold.penta_fold import branches, replay, report_site, sample_board, site, slot
from research.penta.input.penta_input import direct


class Fold(unittest.TestCase):
    def setUp(self):
        self.board, self.tokens = sample_board(), [0, 1, 0, 1]

    def test_geometry(self):
        for delay in [13, 32, 97]:
            cells = set()
            for n in range(-700, delay+700):
                key = site(delay, n), slot(delay, n)
                self.assertNotIn(key, cells)
                cells.add(key)
                self.assertLessEqual(abs(site(delay, n)-site(delay, n-1)), 1)
            for b in range(20):
                self.assertEqual(site(delay, delay+24*b), -18*b-1)
                self.assertEqual(site(delay, -18*b), -18*b-1)
        self.assertEqual(report_site(0), 179)
        for b in range(100):
            self.assertEqual(report_site(434+403*b), -18*b-1)
        counts = Counter(report_site(n) for n in range(6000))
        self.assertLessEqual(max(counts.values()), 23)

    def test_closed_cone(self):
        expected = list(self.board.shuttle(self.tokens, 14))
        raw = replay(self.board, self.tokens, 14)
        self.assertEqual(expected, raw.visits)
        self.assertEqual(raw, replay(self.board, self.tokens, 14, whole=False))
        hits = [r for r in raw.reports if r.high]
        self.assertEqual([(r.visit, r.tick, r.site) for r in hits],
                         [(3, 19859, -9163), (7, 45599, -21043), (13, 84209, -38863)])
        self.assertEqual(raw.admissions, [225420, 517140, 954720])
        self.assertEqual((len(raw.launches), len(raw.contacts)), (120, 126))
        for tick, x, w, i in raw.contacts:
            self.assertEqual(tick % 39, 0)
            self.assertEqual(x, -18*(tick//39)-1)
            if i is not None:
                matches = [b for sent, _, dest, lane, delay in raw.launches
                           for b in [sent//39]
                           if (dest, lane) == (w, i) and
                           sent+24*b+delay+18*(tick//39) == tick]
                self.assertEqual(len(matches), 1)

    def test_intercept(self):
        original = replay(self.board, self.tokens, 14, whole=False)
        child = replay(self.board, self.tokens, 14, cut={(1, 82)}, whole=False)
        lost = replay(self.board, self.tokens, 14, drop={3}, whole=False)
        self.assertEqual(child.visits[:7], original.visits[:7])
        self.assertFalse(child.visits[7].alarm)
        self.assertEqual(child.admissions, [225420, 954720])
        self.assertEqual(lost.visits, original.visits)
        self.assertEqual(lost.admissions, [517140, 954720])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for long receiver cones")
    def test_raw_alarm(self):
        a = replay(self.board, self.tokens, 8, whole=False)
        _, r = direct(228000, a.admissions)
        self.assertEqual((r.end, r.mismatch), (226644, 226644))
        _, still = direct(225419, a.admissions)
        self.assertIsNone(still.end)
        self.assertIsNone(still.mismatch)

    def test_no_alarm(self):
        b = replay(self.board, [0, 0, 0], 8, whole=False)
        self.assertEqual(b.admissions, [])
        self.assertFalse(any(r.high for r in b.reports))

    def test_bad(self):
        with self.assertRaises(ValueError):
            branches(self.board, 2)
        with self.assertRaises(ValueError):
            replay(self.board, [4, 4, 4], 1)
