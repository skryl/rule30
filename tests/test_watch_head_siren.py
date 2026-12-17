import unittest
from itertools import product

from research.compass_bell.overview.compass_bell import Target
from research.compass_queue.overview.compass_queue import Board, evolve
from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Program, words
from research.watch.program.watch_program import STABLE
from research.watch_head.siren.watch_head_siren import (
    DELAY, LEFT, Echo, Reception, diagnostic, echo, enable, listen, schedule, setup, spacer,
)


class Receiver(unittest.TestCase):
    def test_guard_omits_site_two(self):
        for bits in product("01", repeat=8):
            a, c, d, e, f, g, h, i = bits
            left = a+"000"+c+d
            right = e+f+g+h+i
            self.assertEqual(enable(left+"0"+right), enable(left+"1"+right))

    def test_long_aperture(self):
        for tail in range(32):
            m = setup(space=spacer(8+32*tail, 10))
            self.assertEqual(listen(m, 6, "python")[1], Reception(6, 0, 0, 0))
            n = setup(space=spacer(10+32*tail, 10))
            self.assertEqual(listen(n, 6, "python")[1].first, None)

    def test_canonical_wall(self):
        self.assertEqual(len(LEFT), 155)
        for value in STABLE:
            m = setup(space=spacer(value, 13))
            self.assertEqual((m.row.left, m.row.right), (LEFT, "0"))
            self.assertEqual(int(cone(m.row, 1, 14)[::-1], 2), value)
            report = listen(m, 120, "python")[1]
            self.assertIsNone(report.first)
            self.assertEqual(report.rearmed, 11)

    def test_delayed_false_positive(self):
        m = setup(space=spacer(DELAY, 3080))
        self.assertEqual(listen(m, 3080)[1], Reception(3070, 3066, 306, 301))
        self.assertEqual(listen(m, 3069, "python")[1].first, None)

    def test_splice(self):
        for data in ("", "1", "010"):
            panel = Board(0, data)
            for k in range(4):
                m = setup("01", cut=k, space="1101001", panel=panel)
                j = panel.distance(k)
                seed = int(panel.header[::-1], 2) << j
                self.assertEqual(m.suffix(m.offset-j), evolve(seed, 1+m.age*panel.P))
                self.assertEqual(m.ray(k), m.offset-j)
                self.assertEqual(m.datum(k) & 1, 0)
                self.assertLess(m.ray(k+1), m.ray(k))

    def test_calibrated_bands(self):
        for k, pad in product(range(4), (0, 2, 12, 20)):
            m = setup(cut=0, space=spacer(pad, 6))
            data = echo(m, k, 4, "python")[1]
            self.assertEqual((data.previous, data.bit), (1, 0))
            tick = m.panel.P*((4 << k)-1)
            self.assertEqual(data.site, m.ray(k)+tick)
            raw = sample(m.row, [(data.tick, data.site, 1)], "python")[1][0]
            self.assertEqual(int(raw), data.polarity)

    def test_packet_accounting(self):
        for rules in product(words(1), repeat=2):
            for marked in (0, 1):
                p = Target(Program(rules), marked)
                for w in words(2):
                    events = list(schedule(p, w, 32))
                    expected = next((4*i for i, (j, x) in enumerate(p.program.states(w, 8))
                                     if marked == j and x.startswith("1")), None)
                    self.assertEqual(next((e.pop for e in events if e.low), None), expected)
                    for e in events:
                        self.assertLess(e.end, e.age)
                        self.assertLessEqual(e.age-e.end, 1 << e.tap)
                        self.assertEqual(e.tap, 12*e.packets+4)

    def test_generated_mark(self):
        p = Target(Program(("1", "", "", "")), 1)
        x = list(schedule(p, "1", 4))
        self.assertEqual([e.low for e in x], [False]*4+[True])
        self.assertEqual((x[4].tap, x[4].age), (28, 41875931136))

    def test_bad_input(self):
        with self.assertRaises(ValueError):
            spacer(1, 10)
        with self.assertRaises(ValueError):
            setup(cut=-1)
        with self.assertRaises(ValueError):
            echo(setup("1"), 0, 3)

    @unittest.skipUnless(EXE.is_file(), "long native replay")
    def test_empty_echo(self):
        for cut, expected in [(1, Echo(-22, 1, 79840, 79840, 1, 0)),
                              (4, Echo(-25, 0, 79840, 79847, 1, 0))]:
            m = setup(cut=cut, space=spacer(2, 6))
            self.assertEqual(echo(m)[1], expected)

    @unittest.skipUnless(EXE.is_file(), "long native diagnostic replay")
    def test_fixed_edge(self):
        _, pulse, before, after = diagnostic()
        self.assertEqual((pulse.tick, pulse.site), (79840, 79847))
        self.assertEqual((before, after), ("00010010100", "00010010101"))
