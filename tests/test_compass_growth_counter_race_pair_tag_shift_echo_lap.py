import unittest

from research.compass_growth.counter_race_pair_tag_shift.compass_growth_counter_race_pair_tag_shift import raw, tape
from research.compass_growth.counter_race_pair_tag_shift_echo_lap.compass_growth_counter_race_pair_tag_shift_echo_lap import (
    Layout, PROGRAM, U, encode, interrupt, observe, period, replay, trace,
)
from research.general.orbits.orbits import sample


class TestShiftEchoLap(unittest.TestCase):
    def test_perpetual_reappend(self):
        for v in "01":
            layout = Layout(0, v)
            self.assertEqual((layout.x, layout.delay), (765, 110))
            trial, items = replay(0, v, laps=100)
            self.assertEqual(tuple(observe(layout.cursor(), trial.clock, trial.data)), trial.reports)
            self.assertEqual(trial.alarms, (None, None))
            producer = 4+int(v)
            for k in range(1, 101):
                i = 60*k+1+2*int(v)
                self.assertEqual(items[i], ("1", producer, 2*int(v)))
                self.assertEqual(PROGRAM.rules[i % 12], U[v])
                self.assertEqual(trial.data[layout.contact(0, k)[0]], v)
                producer = i

    def test_every_pop(self):
        for n, v in ((0, "0"), (0, "1"), (3, "00"), (3, "01")):
            layout = Layout(n, v)
            for marked in (False, True):
                trial, items = replay(n, v, marked, backend="python")
                inputs = layout.word(marked)
                for i, (phase, q) in enumerate(PROGRAM.states(inputs, len(items))):
                    self.assertEqual(phase, i % 12)
                    if i < len(items):
                        self.assertEqual(q[0], trial.reports[8+22*(i//12)][i % 12])
                    else:
                        self.assertEqual(bool(q), marked)
                self.assertEqual(i, len(items))
                if not marked:
                    self.assertEqual(len(items), 12*(3*layout.c+len(v)))
                    self.assertEqual(trial.reports[-1], "")
                    self.assertEqual(trial.alarms, (layout.stop+8, layout.stop+11))

    def test_characteristics(self):
        for d in (0, 1, 109, 110, 111, 257, 440, 1001, 1100):
            for v in "01":
                change = interrupt(0, v, 0, d, laps=10)
                other = str(1-int(v))
                self.assertEqual(change.edit, (1+d, 765+d))
                self.assertEqual(change.after, "".join(v if 110*k < d else other for k in range(11)))
        for j, d in ((0, 17), (1, 528), (1, 1057), (1, 2368)):
            result = interrupt(3, "01", j, d)
            self.assertEqual(result, interrupt(3, "01", j, d, backend="python"))
            for k, (t, x) in enumerate(result.samples):
                self.assertEqual(x-t, 2503-22*j-1)
                self.assertEqual(result.after[k] != result.before[k], 528*k >= d)

    def test_cursor(self):
        g = Layout(19, "11")
        s = g.cursor()
        for t in range(5*g.delay):
            k, u = divmod(t, g.delay)
            self.assertEqual(s.q, g.x+k*g.delay+2*max(0, u-g.delay//2))
            self.assertEqual(s.inside, u < 44)
            self.assertEqual(s.stage, min(k, 2))
            s = s.advance()

    def test_single_strip(self):
        g = Layout(3, "01")
        for marked in (False, True):
            z = encode(g, marked)
            self.assertEqual(z.right, "0")
            self.assertEqual(z.data[:-47], encode(Layout(3, "00"), marked).data[:-47])
            k = raw(tape(3, 3 if marked else None))
            lo = z.start-300
            hi = g.x-len(trace(g))
            _, (expected,) = sample(k, [(92+22*(g.c+2), lo, hi-lo+1)], "python")
            self.assertEqual(expected, "".join(str(z[i]) for i in range(lo, hi+1)))

    def test_short_periods(self):
        for v in "01":
            self.assertEqual(period(Layout(0, v)), 2)
        for a in "01":
            x, y = (Layout(19, a+b) for b in "01")
            self.assertEqual((x.c, x.delay, x.x), (128, 2816, 11655))
            self.assertEqual(trace(x)[:23], trace(y)[:23])
            for g in (x, y):
                self.assertEqual(period(g), 256 if a == "1" else 8)
        with self.assertRaises(ValueError):
            period(Layout(3, "11"))
        for n, v in ((0, ""), (0, "01"), (0, "2"), (-1, "1")):
            with self.assertRaises(ValueError):
                Layout(n, v)
        with self.assertRaises(ValueError):
            interrupt(0, "1", 1, 10)
        with self.assertRaises(ValueError):
            interrupt(0, "0", 0, 661)


if __name__ == "__main__":
    unittest.main()
