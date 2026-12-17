"""One-pair Queue replay and separate four-walker motion tests."""
import unittest

from research.compass.winch import compass_winch as winch
from research.compass_queue.overview.compass_queue import encode, header
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


def position(walker):
    return walker.site*walker.denominator+walker.part


def roles(lane):
    return {lane.x, lane.y, lane.z, lane.fourth}


class Winch(unittest.TestCase):
    def run_commands(self, rules, word, count):
        p = Program(rules)
        t = winch.observe(encode(p, word), len(rules), len(header(p)), count)
        winch.validate(p, word, t)
        return t

    def test_silent_table(self):
        for w in words(2):
            t = self.run_commands(("",), w, 3)
            self.assertEqual([e.bit for e in t.events], [*map(int, w), None])
            self.assertTrue(t.events[-1].reports(None))

    def test_generation_and_empty(self):
        t = self.run_commands(("0",), "1", 3)
        self.assertEqual([e.bit for e in t.events], [1, 0, None])
        self.assertEqual([e.seen for e in t.events], [587, 523863, 2096728])
        self.assertEqual(t.events[0].turns, (196176,))
        self.assertEqual(t.events[1].lag, t.events[0].after_write)

    def test_survivor(self):
        t = self.run_commands(("0",), "10", 1)
        e, = t.events
        self.assertEqual((e.survey, e.extra, e.capture, e.finish),
                         (30289, 63058, 153170, 1242706))
        self.assertGreater(e.after_write, e.after_read)

    def test_speeds(self):
        for d in range(1, 5):
            c = 7*(8+2*(1 << d))
            for a in range(-2*c, 2*c+1, 7):
                for v in (-56, -8, -7, -1, 0, 1, 7, 8, 14, 21, c):
                    w = winch.Walker(c)
                    w.site, w.part = divmod(a, c)
                    old = w.site
                    w.small(v)
                    self.assertLessEqual(abs(w.site-old), 1)
                    self.assertEqual(position(w), a+v)
                    self.assertEqual(w.origin(), a+v == 0)

    def test_synthetic_cycles(self):
        # Exercise several transfers and the high-mode fold independently
        # of the setup that gives the markers their starting positions.
        for short, h in ((False, 3), (True, 37), (True, 64), (True, 411)):
            t = winch.Trial(encode(Program(("",)), ""), 1, 1, 500000)
            lane = t.lane
            first = roles(lane)
            epoch = 512
            lane.x.move(h-t.p)
            lane.z.move(epoch)
            turns = t.expand(short, lane.x, lane.y, lane.z, lane.fourth)
            k = 1 if short else h
            self.assertEqual(turns, tuple(t.p+(8**i-1)*epoch for i in range(1, k+1)))
            self.assertEqual(first, roles(lane))
            power = t.p
            while power <= h:
                power *= 2
            self.assertEqual(position(lane.x), 7*(power-h))
            self.assertEqual(position(lane.y), 7*h)
            self.assertTrue(lane.z.origin() and lane.fourth.origin())
            self.assertEqual(lane.shade, (power//t.p) % 7)

    def test_bounds(self):
        p = Program(("1", ""))
        args = (encode(p, "1"), 2, len(header(p)))
        with self.assertRaises(ValueError):
            winch.observe(*args, 0)
        with self.assertRaises(TimeoutError):
            winch.observe(*args, 1, limit=1000)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the native cross-check")
    def test_native_samples(self):
        p = Program(("0",))
        t = self.run_commands(p.rules, "1", 1)
        winch.verify(p, "1", t)

    def test_generated_mark(self):
        t = self.run_commands(("1", ""), "1", 2)
        self.assertEqual([e.reports(1) for e in t.events], [False, True])
        self.assertEqual([e.seen for e in t.events], [2312, 2095378])


if __name__ == "__main__":
    unittest.main()
