import unittest

from research.track.landing.track_landing import PITCH, Window, example
from research.track.uniform.track_uniform import BLOCK, TURN, visits


class LandingTests(unittest.TestCase):
    def test_station_phases(self):
        for w in ("1", "00100", "00000", "010111001000"):
            for v in visits("010", w, 260):
                if v.command not in (0, 1, 9, 153, 201, 260):
                    continue
                window = Window(v)
                for flare in (False, True):
                    for r in range(1, PITCH+1):
                        for phase in (0, 19, 124):
                            slot = window.select(phase, r, flare=flare)
                            c = window.copy(slot)
                            x = c.tick-r
                            self.assertEqual((38+x+39*c.tick if flare else x) % PITCH, phase)
                    for r in (5, 143, v.tick-v.west):
                        rows = [window.copy(s) for s in range(PITCH)]
                        got = {(38+40*c.tick-r if flare else c.tick-r) % PITCH for c in rows}
                        self.assertEqual(got, set(range(PITCH)))

    def test_no_overlap(self):
        for w in ("00000", "00100", "01"*9):
            last = 0
            for v in visits("010", w, 390):
                win = Window(v)
                a, b = win.copy(0), win.copy(142)
                self.assertLess(last, a.west)
                self.assertLess(a.east, b.west)
                self.assertLess(b.east, b.tick)
                self.assertEqual(win.stride % TURN, 0)
                self.assertEqual(a.arrival(a.west) % BLOCK, 0)
                self.assertEqual(b.arrival(b.east) % 35, (v.tick-1) % 35)
                last = b.tick

    def test_reports(self):
        for r in (1, 6, 43, 892248):
            for phase in (0, 124, 142):
                self.assertEqual(example("010", "00000", 320, phase, r), [220, 260, 300])
                self.assertEqual(example("010", "00100", 320, phase, r), [])

    def test_bounds(self):
        w = Window(next(visits("0", "0")))
        with self.assertRaises(ValueError):
            w.select(124, 0)
        with self.assertRaises(ValueError):
            w.copy(143)
