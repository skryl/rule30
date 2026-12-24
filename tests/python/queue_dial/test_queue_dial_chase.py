import unittest

from research.queue_dial.chase.queue_dial_chase import follow, phase, replay
from research.general.rule30.rule30 import Program
from research.general.orbits.orbits import sample
from research.queue_dial.bearing.queue_dial_bearing import initial


class Chase(unittest.TestCase):
    def test_generated(self):
        p = Program(("1", "0"))
        _, low, _, stopped = replay(p, "01", 3)
        _, high, _, live_stop = replay(p, "10", 3)
        self.assertEqual(low[2].controls, high[2].controls)
        self.assertFalse(low[2].high)
        self.assertTrue(high[2].high)
        self.assertTrue(stopped)
        self.assertFalse(live_stop)
        for visits in (low, high):
            self.assertEqual(visits[0].pair, 0)
            for a, b in zip(visits, visits[1:]):
                self.assertEqual(a.stop, b.pair)
                self.assertLessEqual(a.echo, b.start)
                self.assertGreater(a.stop, a.pair)
        self.assertEqual(-1-2*low[2].stop-low[2].side, -26)
        self.assertEqual(-1-2*high[2].stop-high[2].side, -27)

    def test_plain(self):
        for w in ("00", "01", "10", "11"):
            _, reads, _, empty = replay(Program(("",)), w, 3, west=1)
            self.assertEqual([d.high for d in reads], [c == "1" for c in w])
            self.assertTrue(empty)
            if w[0] == "1":
                self.assertEqual(reads[0].echo, reads[1].start)

    def test_previous_strip_returns(self):
        # This timing alternative inspects the whole old strip. Check
        # every intervening tick on the same orbit, including misses.
        p = Program(("",))
        for w in ("00", "01", "10", "11"):
            seed = initial(p, w)
            _, (a, b), _, _ = replay(p, w, 2)
            pin = -1 - 2*a.stop - a.side
            width = len(seed.data)-pin
            times = [1, *range(b.start, b.echo+1)]
            _, (template, *rows) = sample(seed, [(t, t+pin, width) for t in times])
            matches = [s for s, row in enumerate(rows) if row == template]
            cycle = b.controls.front if a.high else b.controls.front//2
            self.assertEqual(matches, list(range(0, b.echo-b.start+1, cycle)))
            self.assertEqual(matches[4 if a.high else 8], 4*b.controls.front)

    def test_far_west_repeats(self):
        # Isolate the light-cone effect on the tick-one seed. This fixed
        # site is illustrative, not a claim about a simulated contact.
        seed = initial(Program(("",)), "00")
        a = -1024
        times = [1+143*k for k in range(4)]
        _, (template, *rows) = sample(seed, [(t, t+a, len(seed.data)-a) for t in times])
        for row in rows:
            self.assertEqual(row[:128], template[:128])
            self.assertNotEqual(row, template)

    def test_period(self):
        for z in range(143):
            for t in range(143):
                self.assertEqual(phase(z+143, t), phase(z, t))
                self.assertEqual(phase(z, t+143), phase(z, t))

    def test_both_sides_at_every_offset(self):
        # Synthetic inputs to the probe only. The physical tests above
        # have no intervention or supplied echo.
        z = 157
        for h in (1, 2, 5):
            for i in range(8*h):
                t = 0

                def advance():
                    nonlocal t
                    t += 1

                def pair(a):
                    self.assertEqual(a, z+t)
                    self.assertLessEqual(t, i//2)
                    return phase(z, t) ^ ((2 >> (i % 2)) if t == i//2 else 0)

                def cell(a, side):
                    self.assertEqual(t, 4*h)
                    self.assertEqual((a, side), (z+i//2, i%2))
                    return (phase(a, 0) >> (1-side)) & 1

                self.assertEqual(follow(h, z, pair, cell, advance), (True, z+i//2, i%2))
                self.assertEqual(t, 4*h)
