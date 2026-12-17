from unittest import TestCase

from research.compass_queue.overview.compass_queue import launch
from research.general.rule30.rule30 import words
from research.watch_head_canal.dock_echo.watch_head_canal_dock_echo import PROGRAM, tick
from research.watch_head_canal.east.watch_head_canal_east import cutoff, east, radius, search


class East(TestCase):
    def test_echo(self):
        for n in (0, 1, 5, 100):
            u = tick(6+2*n)
            for w in ("1", "100", "10000", "100000"+"00"*n):
                start = 1-41*(u+28080+9)+u-tick(len(w))
                self.assertEqual(cutoff(w, start, 533, 14), 10+2*n)
                self.assertEqual(search(PROGRAM, 1, w, start, 533, 14), len(w) < 6)

    def test_bound(self):
        for w in words(5):
            if not w:
                continue
            for k in range(2, 6):
                a = launch(0, "01")
                t = 3*(launch(3*k, w)-a)
                x = east(-87, 143, 3, a, k, w)
                self.assertGreaterEqual(5*(x+230)+4*3*a, t)
                if w[0] == "1":
                    self.assertGreaterEqual(7*(x+230)+4*3*a, 3*t)
                    self.assertGreaterEqual(cutoff("01", -87, 143, x-t//3), k)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            radius(0, 0, 0)
        with self.assertRaises(ValueError):
            east(0, 1, 3, 0, 1, "")
