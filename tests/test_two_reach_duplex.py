from itertools import product
from pathlib import Path
import re
from unittest import TestCase

from research.general.orbits.orbits import sample
from research.two_feedback.five.two_feedback_five import PACKETS, evaluate
from research.two_feedback.full.two_feedback_search import path
from research.two_reach.first.two_reach_first import dense
from research.two_reach.monitor.two_reach_monitor import BLOCK
from research.two_reach.duplex import two_reach_duplex as mux


class DuplexTest(TestCase):
    def test_one_stationary_column(self):
        for s, d in ((0, 0), (1, 13), (4, 98)):
            for w in product(range(2), repeat=4):
                t = [(57*j+1+d, d, 1) for j in range(len(w))]
                _, raw = sample(dense(w, s), t)
                self.assertEqual(mux.column(map(int, raw), s, d=d), w)
                _, raw = sample(dense(mux.column(w, s, d=d), s), t)
                self.assertEqual(tuple(map(int, raw)), w)

    def test_same_program_two_outputs(self):
        data = (0, 1, 1, 0, 1)
        program = (1, 1, 0, 1, 0)
        for aligned, s in product((False, True), (0, 2, 4)):
            for value in (data, mux.inverse(data, program, s, aligned=aligned)):
                w = mux.stream(value, program)
                r = dense(w, s)
                states = [(429*(j+1), -198*(j+1), 8) for j in range(len(data))]
                taps = [(t, i+626, 1) if aligned else (627*j+1, 0, 1)
                        for j, (t, i, _) in enumerate(states)]
                _, raw = sample(r, states)
                self.assertEqual([PACKETS.index(int(x[::-1], 2)) for x in raw],
                                 [evaluate(program[:j+1], s) for j in range(len(data))])
                _, raw = sample(r, taps)
                observed = tuple(map(int, raw))
                self.assertEqual(mux.inverse(observed, program, s, aligned=aligned), value)
                if value == mux.inverse(data, program, s, aligned=aligned):
                    self.assertEqual(observed, data)
                _, full = sample(r, [(57*j+1, 0, 1) for j in range(len(w))])
                self.assertEqual(mux.column(map(int, full), s), w)

    def test_gate_witnesses(self):
        plans = []
        for table in range(16):
            t, site = mux.gate(table)
            self.assertIn(site+6*t//13, range(7, 11))
            for halt, data in product(range(2), repeat=2):
                state = 0 if halt else 4
                z = (PACKETS[state] << 57) | BLOCK[data]
                a, sizes, plan = path(z, 65, t)
                plans.append(plan)
                self.assertGreater(sizes[-1], mux.TAPS[table])
                self.assertEqual(a[-1] >> mux.TAPS[table] & 1,
                                 table >> (2*halt+data) & 1)
        root = Path(__file__).resolve().parents[1]
        text = (root / "Rule30" / "TwoReachEastGate.lean").read_text()
        self.assertEqual(plans, re.findall(r'"([13]+)"', text))

    def test_live_and_preloaded_branch(self):
        for halt, datum in product(range(2), repeat=2):
            s = 0 if halt else 4
            a, f = (1, 0, datum, 1, 1), (1, 1, 0, 0, 1)
            baseline = dense(mux.stream(a, f), s)
            alternate = dense(mux.stream(a, f, switch=2), s)
            # Two identical swaps leave the initial state unchanged.
            start, origin = 2*429, -2*198
            probes = sorted((start+t, origin+i, 1, g)
                            for g in range(16) for t, i in [mux.gate(g)])
            _, flags = sample(baseline, [x[:3] for x in probes])
            for v, (_, _, _, g) in zip(flags, probes):
                self.assertEqual(int(v), g >> (2*halt+datum) & 1)
            _, full = sample(baseline, [(start, origin-150, 500)])
            _, other = sample(alternate, [(start, origin-150, 500)])
            self.assertEqual([i for i, (x, y) in enumerate(zip(full[0], other[0])) if x != y],
                             [149])
            samples = [(start+39*j, origin-18*j, 8) for j in range(1, 34)]
            _, old = sample(baseline, samples)
            _, edited = sample(baseline, samples, flip=(start, origin-1))
            _, loaded = sample(alternate, samples)
            self.assertEqual(edited, loaded)
            self.assertEqual([x != y for x, y in zip(edited, old)], [bool(halt)]*33)
            self.assertEqual(PACKETS.index(int(edited[9][::-1], 2)),
                             2+datum if halt else 4)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            mux.gate(16)
        with self.assertRaises(ValueError):
            mux.stream((1,), (), switch=0)
        with self.assertRaises(ValueError):
            mux.inverse((1,), (0,), 5)
        with self.assertRaises(ValueError):
            mux.column((1,), 3, d=-1)
        with self.assertRaises(ValueError):
            mux.column((2,))
