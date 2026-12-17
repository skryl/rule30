import unittest

from research.compass_growth.overview.compass_growth import input_word
from research.compass_growth.choice.compass_growth_choice import Layout, decode, flip, operands, replay, retrieve
from research.compass.tally.compass_tally import period
from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Row


class TestCompassGrowthChoice(unittest.TestCase):
    def test_arbitrary_split(self):
        for x in range(10):
            for y in range(10):
                self.assertEqual(operands(input_word(x, y)), (x, y))
        # The same total can have different tap distances and growth.
        a, b = Layout(2, 1), Layout(1, 2)
        self.assertEqual((a.start, b.start), (3, 3))
        self.assertEqual((a.gain(0), b.gain(0)), (2, 1))
        self.assertNotEqual(a.header, b.header)

    def test_one_snapshot(self):
        for x, y in ((0, 0), (1, 1), (0, 2), (2, 0)):
            d = Layout(x, y)
            row = d.encode("python")
            t = d.time(d.opening)
            self.assertEqual((row.start, len(row.data)), (-2*t, 2*t+len(d.header)))
            # The decoder must ignore both exterior changes.
            r = 2*t
            cropped = Row(cone(row, -r, r+1), -r, "1", "1")
            self.assertEqual(decode(cropped, r), (d, d.opening))

    def test_input_between_decisions(self):
        d = Layout(1, 1)
        seed = d.encode("python")
        start = d.time(d.opening)
        k = len(d.data)
        ticks = (0, 1, 10, 13, 201, 257, 503, 769, 1001)
        windows = [(t, t, k+2) for t in ticks]
        _, raw = sample(seed, windows, "python")
        for t, bits in zip(ticks, raw):
            self.assertEqual(retrieve(Row(bits), k, start+t), d.data)
            if (start+t) % period(k) == 0:
                self.assertEqual(bits, d.header)

    def test_repeated_test(self):
        for x, y in ((0, 0), (1, 0), (0, 1), (1, 1), (0, 2)):
            d = Layout(x, y)
            _, log = replay(x, y, 2, "python")
            self.assertEqual((log[0].x, log[0].y), (x, y))
            self.assertEqual((log[-1].x, log[-1].y), (d.amount(2), 0))
            for e, f in zip(log, log[1:]):
                self.assertEqual(e.decision.after, f.visit.point)
                self.assertEqual(e.decision.written, f.visit.out)
                self.assertEqual(e.tick+e.decision.delay, f.tick)
            for j in range(2):
                a, b = [v for v in log if v.visit.level == j and not v.visit.out
                        and v.visit.age == d.finish(j)]
                self.assertEqual(a.visit.point, b.visit.point)
                self.assertEqual((a.x, a.y), (b.x, b.y))
                self.assertEqual(b.tick-a.tick, d.spacing(j+1))
                self.assertEqual((a.action, b.action), ("repeat", "grow"))

    def test_no_growth(self):
        d = Layout(1, 3)
        self.assertEqual(d.gain(1), 0)
        _, (a, b) = flip(1, 3, 1, "python")
        self.assertEqual((a.decision.action, b.decision.action), ("advance", "repeat"))
        self.assertNotEqual(a.stop, b.stop)

    def test_selective_edit(self):
        _, (a, b) = flip(2, 1, 0, "python")
        self.assertEqual((a.tick, a.ray, a.edit), (3074, -18, (1029, 1011)))
        self.assertEqual((a.stop, b.stop), (-21, -18))
        self.assertEqual((a.adjacent_toggle, b.adjacent_toggle), (0, 1))
        self.assertEqual((a.decision.delay, b.decision.delay), (1, 1021))
        self.assertEqual((a.decision.written, b.decision.written), (0, 1))
        self.assertEqual(a.decision.point, b.decision.point)

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        name, log = replay(1, 1, 2)
        self.assertNotEqual(name, "python")
        self.assertEqual(log, replay(1, 1, 2, "python")[1])
        self.assertEqual(flip(0, 0, 1)[1], flip(0, 0, 1, "python")[1])

    def test_validation(self):
        for call in (lambda: Layout(-1, 2), lambda: replay(0, 0, 0),
                     lambda: flip(1, 2, -1), lambda: decode(Row("1"), 0),
                     lambda: decode(Row("0000"), 16), lambda: operands("11"),
                     lambda: operands("10010")):
            with self.assertRaises(ValueError):
                call()
