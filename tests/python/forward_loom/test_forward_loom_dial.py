import unittest
from itertools import product

from research.compass_queue.overview.compass_queue import launch
from research.compass.tally.compass_tally import evolve
from research.forward_loom.depth.forward_loom_depth import raw
from research.forward_loom.dial.forward_loom_dial import Trial, compile_rate, lag, negative, requests
from research.forward_loom.glass.forward_loom_glass import panel
from research.forward_loom.ratio.forward_loom_ratio import plan
from research.general.rule30.rule30 import Program
from research.general.sparse_tag.sparse_tag import PROGRAM, U, source


class DialTest(unittest.TestCase):
    def test_all_six_bit_tables(self):
        q = panel(Program(("1",)), 3, lambda i, b: i != 3)
        pivot = 10
        initial = int(q.clock.row.data[::-1], 2)
        for answers in product((0, 1), repeat=6):
            probes = [Trial(i, (2*i+1) << i, b) for i, b in enumerate(answers)]
            m = compile_rate(q, 3, probes)
            self.assertEqual(m % 16, 1)
            for trial in probes:
                t = (m*trial.date) % (2 << pivot)
                x = evolve(initial, q.clock.period*t)
                self.assertEqual((x >> 2) & 1, trial.value)
            for i, site in enumerate(q.slots):
                for head in ("0", "1"):
                    t = (m*launch(3*i, head)) % (2 << pivot)
                    x = evolve(initial, q.clock.period*t)
                    pair = x >> (site-1-q.clock.row.start) & 3
                    self.assertEqual(pair >> 1, int(head))
                    self.assertEqual(pair == 2, i == 3 and head == "1")

    def test_many_off_dates(self):
        for u in range(1, 11):
            N = 56*u+28
            p = plan(N)
            dates = list(requests(N))
            self.assertEqual(len(dates), 2*u+1+p.index-N-2)
            self.assertTrue(all(x.order < y.order for x, y in zip(dates, dates[1:])))
            for x in dates:
                self.assertEqual(x.date & -x.date, 1 << x.order)
                self.assertLessEqual(x.order+4, 3*p.index+1)
            for m in range(2*u+1):
                w = negative(u, m)
                self.assertEqual(len(w), N)
                self.assertIsNone(source(w).mark)
            self.assertEqual(negative(u, 2*u), raw(2*u, 2*u, 0))

    def test_coherent_window(self):
        for u in range(1, 5):
            w = raw(3*u, u, 0)
            p = plan(len(w))
            path = list(PROGRAM.states(w, p.index))
            for m in range(u):
                i = len(w)+14*m+7
                shift = lag(p.index, i)
                k = 28*(m+1)
                self.assertGreaterEqual(i-k, 42*u)
                a = path[k][1]
                self.assertTrue(a.endswith(U))
                y = a[:-7] + "0"*7
                for j, (phase, other) in enumerate(PROGRAM.states(y, i-k), k):
                    r, actual = path[j]
                    self.assertEqual(r, phase)
                    self.assertEqual(len(actual), len(other))
                    self.assertEqual([t for t, (b, c) in enumerate(zip(actual, other))
                                      if b != c], [i-j])
                    self.assertEqual(launch(3*j, actual)+shift,
                                     launch(3*j, other)+(1 << (3*p.index+4)))
                self.assertEqual(path[i][0], 7)
                self.assertEqual(path[i][1][0], "1")
                self.assertEqual(other[0], "0")

    def test_invalid(self):
        q = panel(Program(("1",)), 1, lambda i, b: b)
        for trials in [[Trial(0, 2, 1)], [Trial(1, 2, 0)],
                       [Trial(0, 1, 0), Trial(0, 3, 1)]]:
            with self.assertRaises(ValueError):
                compile_rate(q, 1, trials)
