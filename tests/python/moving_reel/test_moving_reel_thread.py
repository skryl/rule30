import unittest

from research.moving_reel.thread.moving_reel_thread import install, replay, wire


class ThreadTest(unittest.TestCase):
    def test_single_input(self):
        a, b = install(0, 7), install(1, 7)
        self.assertEqual([j for j in range(a.start, 10) if a[j] != b[j]], [-1])
        self.assertEqual(a[4], 0)

    def test_unmodified(self):
        for b in (0, 1):
            r = replay(b, 16, trace=True, east="110010110101101")
            self.assertEqual(r.pins, str(b)*17)
            self.assertEqual(r.taps, str(b)*16)
            self.assertEqual(r.duals, str(1-b)*16)

    def test_every_edit(self):
        for b in (0, 1):
            for phase in (0, 8):
                r = replay(b, 8, edits=[(2, phase)], trace=True)
                self.assertEqual(r.pins, str(b)*3+str(1-b)*6)
                n = 2+(phase == 8)
                self.assertEqual(r.taps, str(b)*n+str(1-b)*(8-n))
                self.assertEqual(r.duals, str(1-b)*n+str(b)*(8-n))

    def test_combined(self):
        edits = [(0, 0), (0, 8), (2, 0), (3, 8), (4, 8)]
        a = replay(1, 6, "python", edits=edits)
        b = replay(1, 6, edits=edits, trace=True)
        self.assertEqual(a[1:], b[1:])
        self.assertEqual(a.pins, "1110100")
        self.assertEqual(a.taps, "010010")

    def test_drum_schedule(self):
        self.assertEqual(wire(2, 4, 3, 2, 49, 1), (1057, 7057))
        u, v = wire(0, 1, 0, 0, 49, 0)
        for edits in ([], [(u, 8)]):
            r = replay(1, v, edits=edits)
            self.assertEqual(r.taps[u], "1")
            self.assertEqual(r.pins[v], "0" if edits else "1")

    def test_bounds(self):
        with self.assertRaises(ValueError):
            replay(1, 4, edits=[(4, 8)])
        with self.assertRaises(ValueError):
            wire(1, 1, 2, 4, 34, 0)
