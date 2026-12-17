"""Replays for the stationary six-site register in the five-rule source."""

import unittest

from research.bobbin.loop.bobbin_loop import (
    CONTACT, EXE, INVERSE_EXE, K, P, PERIOD, X, Y, Z, decode, flush, initial, replay, sweep,
)


class Source(unittest.TestCase):
    def test_seven_sweep_drain(self):
        for r in range(20):
            stages = flush(r)
            self.assertEqual(stages[0], Y*r+K+P)
            self.assertEqual(stages[1], Y*(r+1)+"0"+Z)
            self.assertEqual(sum(map(len, stages)), 31*r+54)
            self.assertEqual(stages[-1], "")
            self.assertEqual(sweep(Y*(r+1)+P), (Y*(r+1)+Z, 4))

    def test_newest_return(self):
        word = Y+P
        for r in range(50):
            self.assertEqual(word, Y*(r+1)+P)
            for letter in (Z, Y+X, Y+P):
                word, phase = sweep(word)
                self.assertEqual((word, phase), (Y*(r+1)+letter, 4))

    def test_bad_inputs(self):
        for bits in ("", "2", "01", "10"):
            with self.assertRaises(ValueError):
                decode(bits)
        with self.assertRaises(ValueError):
            flush(-1)
        with self.assertRaises(ValueError):
            initial(2, 3)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_ordinary(self):
        u, v = initial(4, 0), initial(4, 1)
        self.assertEqual(u.start, v.start)
        self.assertEqual([j for j, (a, b) in enumerate(zip(u.data, v.data), u.start)
                          if a != b], [2563])
        live = replay(4)
        self.assertEqual(live.windows, ("110000", "001101", "001000", "110000"))
        self.assertEqual(live.markers, (Y, "01100", "01110", Y))
        self.assertEqual(live.selected.older, ("10010", Y, "01110"))
        self.assertEqual(live.selected.fifo, Y+Y+P)
        self.assertEqual(live.changes, "001")
        self.assertEqual(live.alarms, ())
        stop = replay(4, 1)
        self.assertEqual(stop.selected.fifo, K+P)
        self.assertEqual(stop.changes, "110")
        self.assertEqual(stop.alarms, (6489, 76026, 145563, 215100))

    def test_mediation(self):
        stop = replay(4, flip=(1, CONTACT))
        self.assertEqual(stop.changes, "101")
        self.assertEqual(stop.selected.fifo, K+P)
        self.assertEqual(stop.alarms, (6489, 76026, 145563, 215100))
        restored = replay(4, 1, flip=(1, CONTACT))
        self.assertEqual(restored.changes, "010")
        self.assertEqual(restored.selected.fifo, Y+P)
        self.assertEqual(restored.windows[1:], ("001101", "001000", "110000"))
        self.assertEqual(restored.alarms, ())

    def test_two_vetoes_and_exit(self):
        veto_z = replay(4, flip=(PERIOD, 2560), observe=0)
        self.assertEqual(veto_z.windows[2], "001101")
        veto_x = replay(4, flip=(2*PERIOD, 2560), observe=0)
        self.assertEqual(veto_x.windows[3], "001101")
        stop_x = replay(4, flip=(2*PERIOD, 2563), observe=0)
        self.assertEqual(stop_x.windows[2], "001001")
        self.assertEqual(stop_x.alarms, (215100,))

    def test_fresh_y(self):
        later = replay(4, flip=(3*PERIOD+1, CONTACT))
        self.assertEqual(later.selected.fifo, Y+K+P)
        self.assertEqual(later.alarms, (215100,))


if __name__ == "__main__":
    unittest.main()
