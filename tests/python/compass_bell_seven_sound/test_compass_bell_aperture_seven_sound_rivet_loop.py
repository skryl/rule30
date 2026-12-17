import unittest

from research.compass_bell_seven_sound.rivet_loop import compass_bell_aperture_seven_sound_rivet_loop as loop
from research.general.rule30.rule30 import words


class Loop(unittest.TestCase):
    def check(self, initial, j=None, through=240):
        seen = loop.replay(initial, through)
        target = None if j is None else 26*j+25
        end = target if target is not None else through
        self.assertEqual(seen.alarm, target)
        self.assertEqual(seen.missing, target)
        self.assertEqual(seen.markers, tuple(range(12, end+1, 13)))
        self.assertEqual(seen.highs, tuple(range(12, end+(target is None), 13)))
        self.assertEqual(len(seen.contacts), (end+1)//26)
        for i, c in enumerate(seen.contacts):
            self.assertEqual(c, loop.Contact(26*i+24, int(j == i), 0, 1, int(j != i)))

    def test_immortal(self):
        self.assertEqual(len(loop.LEFT), 2444)
        self.assertEqual(len(loop.WEST), 4047)
        self.check(loop.board(""), through=6500)

    def test_single_cell(self):
        for j in (0, 1, 25, 93, 94, 155, 156, 188, 260):
            changed = loop.board("0"*j+"1")
            base = loop.board("")
            self.assertEqual([i for i in range(changed.start-2600, 12)
                              if changed[i] != base[i]], [-26*j-25])
            self.check(changed, j, 26*j+25)

    def test_masks(self):
        for mask in words(5):
            self.check(loop.board(mask), mask.index("1") if "1" in mask else None)

    def test_unrestricted_east(self):
        for seam in loop.SAFE:
            self.check(loop.board("0001001", seam, f"{seam:011b}"*19), 3)

    def test_western_wake(self):
        mask = "001"
        for site in range(-140, -77):
            result = loop.replay(loop.board(mask), 77, (0, site))
            self.assertEqual((result.alarm, result.missing), (77, 77))
            self.assertEqual(result.markers, (12, 25, 38, 51, 64, 77))

    def test_cone(self):
        row = loop.install("1111111000")
        for t, (a, b, c, u, v, w) in enumerate(row.cone(-2, 3, 77)):
            mark = (u, v, w) == (1, 0, 1) or (a, b, u, v, w) == (0, 0, 0, 1, 0)
            self.assertEqual(mark, t % 13 == 12)
            self.assertEqual((c, u, v) == (0, 1, 0), t == 77)
            if mark:
                self.assertEqual(c, int(t != 77))

    def test_source(self):
        for k in range(5):
            for n in range(2**k):
                walk = "1"*(2**k-1)+"0"*n
                _, j, _ = loop.source(walk, k+1)
                self.check(loop.install(walk), j)
        self.assertEqual(loop.source("1111111000", 3), ((36, 78, 183), 2, 293))

    def test_veto(self):
        row = loop.install("1111111000")
        for tick in range(77):
            seen = loop.replay(row, 77, (tick, tick-77))
            self.assertIsNone(seen.alarm)
            self.assertIsNone(seen.missing)
            self.assertEqual(seen.highs, (12, 25, 38, 51, 64, 77))
        self.assertIsNone(loop.replay(row, 77, (76, 1)).alarm)

    def test_bad_input(self):
        for walk in ("11", "100", "10x"):
            with self.assertRaises(ValueError):
                loop.install(walk)
        with self.assertRaises(ValueError):
            loop.board("1", seam=0)
