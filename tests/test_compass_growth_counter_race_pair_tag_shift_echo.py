import unittest
from itertools import product

from research.compass_growth.counter_race_pair_tag_shift_echo.compass_growth_counter_race_pair_tag_shift_echo import (
    A, P, V, PROGRAM, Layout, encode, interrupt, observe, replay, smallest, strip,
)
from research.compass_growth.counter_race_pair_tag_shift.compass_growth_counter_race_pair_tag_shift import raw, tape
from research.compass_growth.counter_race_pair_tag_shift_payload.compass_growth_counter_race_pair_tag_shift_payload import propagates
from research.general.orbits.orbits import sample


class TestShiftEcho(unittest.TestCase):
    def test_every_short_input(self):
        for length in range(1, 6):
            n = smallest(length)
            for w in map("".join, product("01", repeat=length)):
                layout = Layout(n, w)
                for marked in (False, True):
                    trial = replay(n, w, marked, laps=2)
                    self.assertEqual(tuple(observe(trial.streams)), trial.reports)
                    length_stop = 12*(3*layout.c+length-1)
                    if marked:
                        self.assertEqual(trial.alarms, (None, None))
                        self.assertGreater(len(trial.items), length_stop)
                    else:
                        self.assertEqual(trial.alarms, (layout.stop+8, layout.stop+11))
                        self.assertEqual(len(trial.items), length_stop)
                        self.assertEqual(trial.reports[-1], "")
                    for j, x in enumerate(w):
                        for k in range(3):
                            t = 22*j+1+k*layout.delay
                            self.assertEqual(trial.streams[k+1][t], x)
                        p = 12*j+4+int(x)
                        q = 12*(layout.c+j)+2*int(x)+int(marked)
                        r = 6*(4*layout.c-1+2*j)+4+int(marked)
                        self.assertEqual(PROGRAM.rules[p % 12], (A if x == "0" else P)+P)
                        self.assertEqual(PROGRAM.rules[q % 12], A if x == "0" else V)
                        self.assertEqual(trial.items[q], ("1", (p, 2*int(x))))
                        self.assertEqual(trial.items[r], (x, (q, 4)))

    def test_ordinary_commands(self):
        for w in ("10", "10101", "101010011010"):
            n = smallest(len(w))
            layout = Layout(n, w)
            for marked in (False, True):
                trial = replay(n, w, marked, backend="python", laps=90)
                for i, (phase, q) in enumerate(PROGRAM.states(layout.word(marked), len(trial.items))):
                    self.assertEqual(phase, i % 12)
                    if i == len(trial.items):
                        self.assertEqual(bool(q), marked)
                    else:
                        self.assertEqual(trial.reports[11*(i//6)+12][i % 6], q[0])
                self.assertEqual(i, len(trial.items))

    def test_single_strip(self):
        layout = Layout(1, "10101")
        self.assertEqual(layout.ports, (8, 1403, 1623, 1843))
        for marked in (False, True):
            z = encode(layout, marked)
            self.assertEqual(z.start+len(z.data), layout.ports[1]+1)
            self.assertEqual(z.right, "0")
            k = raw(tape(1, 1 if marked else None))
            lo, hi = z.start-300, layout.ports[1]-len(strip(layout))
            age = 92+22*(layout.c+len(layout.payload)-1)
            _, (wanted,) = sample(k, [(age, lo, hi-lo+1)], "python")
            self.assertEqual(wanted, "".join(str(z[i]) for i in range(lo, hi+1)))
            other = encode(Layout(1, "11001"), marked)
            self.assertEqual(z.data[:-91], other.data[:-91])

    def test_filler_before_next_bit(self):
        for r in range(2, 6):
            n = smallest(r)
            for word in map("".join, product("01", repeat=r-1)):
                for k in (1, 2):
                    a, b = (Layout(n, word+v) for v in "01")
                    self.assertEqual(strip(a)[:-2], strip(b)[:-2])
                    self.assertTrue(propagates(strip(a), k*a.delay))
                    self.assertTrue(propagates(strip(b), k*b.delay))

    def test_edits(self):
        for marked in (False, True):
            for d in (0, 1, 110, 220, 221, 330, 440):
                change = interrupt(1, "10101", 2, d, marked)
                self.assertEqual(change.edit, (45+d, 1403+d))
                self.assertEqual(change.sample_times, (45, 265, 485))
                self.assertEqual(change.word_times, (56, 276, 485))
                self.assertEqual([a != b for a, b in zip(change.before, change.after)],
                                 [d == 0, d <= 220, True])
        for j, d in ((0, 0), (1, 110), (0, 220)):
            self.assertEqual(interrupt(0, "01", j, d), interrupt(0, "01", j, d, backend="python"))

    def test_geometry(self):
        for r in range(1, 60):
            n = smallest(r)
            layout = Layout(n, "1"*r)
            self.assertGreater(layout.c, r)
            for k in range(n):
                with self.assertRaises(ValueError):
                    Layout(k, "1"*r)
        for n, w in ((0, ""), (0, "0"), (-1, "1"), (0, "2")):
            with self.assertRaises(ValueError):
                Layout(n, w)
        with self.assertRaises(ValueError):
            interrupt(0, "10", 2, 1)


if __name__ == "__main__":
    unittest.main()
