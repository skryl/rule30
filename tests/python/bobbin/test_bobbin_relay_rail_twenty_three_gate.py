from itertools import product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twenty_three_gate import (
    Gate, control, find, raw, replay, trace, trigger,
)
from research.bobbin.relay.bobbin_relay_rail_twenty_three_watch import board


class TestTwentyThreeGate(TestCase):
    def test_one_cell_inputs(self):
        for k in (0, 1, 5, 12):
            g = find(k, 30)
            self.assertEqual(raw(k, 0, 0), g.seed(0, g.bias))
            p = control(k)
            self.assertGreaterEqual(p, 46*k+3)
            for s, b in product((0, 1), repeat=2):
                row = g.seed(s, b)
                self.assertEqual(row[p], 1-s)
                self.assertEqual(row[-5], b ^ g.bias)
                self.assertEqual((row.left, row.right), (board("").left, board("").right))
                reference = g.seed(0, 0)
                changed = {i for i in range(-372, p+1) if row[i] != reference[i]}
                self.assertEqual(changed, ({p} if s else set()) | ({-5} if b else set()))

    def test_output(self):
        for k, t, d, bias in ((0, 184, 5, 0), (5, 230, 225, 0), (12, 598, 562, 1)):
            g = find(k, 20)
            self.assertEqual(g, Gate(k, t, bias))
            _, traces = replay(g)
            self.assertEqual(trigger(traces), d)
            self.assertGreater(d, 23*k)
            for (s, b), values in traces.items():
                self.assertEqual(values[-1][0], str(1 ^ (s & b)))
                self.assertEqual([v[0] for v in values[:-1:46]],
                                 [v[0] for v in traces[s, 0][:-1:46]])
                self.assertTrue(all(v[0] == "1" for v in values[:23*k+1:46]))
                self.assertTrue(all(v[2] == q[2] and v[1] != q[1]
                                    for v, q in zip(values, traces[s, 1-b], strict=True)))
            if k == 5:
                self.assertEqual(replay(g, backend="python")[1], traces)
                self.assertTrue(all(v[0] == "1" for x in traces.values() for v in x[:-1:46]))

    def test_command(self):
        g = find(5, 10)
        _, traces = replay(g)
        t = trigger(traces)
        for (s, b), x in traces.items():
            _, y = trace(g.seed(s, b), t+1, flip_tick=t)
            self.assertEqual(y[t+1][0] != x[t+1][0], x[t][1] == "0")

    def test_bounds(self):
        with self.assertRaises(LookupError):
            find(5, 4)
        for f, args in ((find, (0, 0)), (control, (-1,)), (raw, (0, 1, 2))):
            with self.assertRaises(ValueError):
                f(*args)
