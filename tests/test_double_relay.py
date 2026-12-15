from itertools import product
from unittest import TestCase

from double_counter import CLOCK, MARKER, State
from double_relay import (HEAD, LARGE, PAIR, PROGRAM, amount, command, decode,
                          family_decode, family_install, family_replay,
                          family_state, family_trial, identify, install,
                          pair_decode, pair_install, pair_replay, pair_state,
                          pair_trial, replay, state, trial)
from orbits import cone, sample
from rule30 import Row


class DoubleRelayTest(TestCase):
    def test_common_launch(self):
        x, y = (install(a) for a in (0, 1))
        self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
        self.assertEqual((x.left, x.right), (CLOCK.left, "0"))
        self.assertEqual([x.start+k for k, (p, q) in
                          enumerate(zip(x.data, y.data, strict=True)) if p != q], [10])
        for a, z in enumerate((x, y)):
            self.assertEqual(cone(z, 0, 9), MARKER)
            self.assertEqual(int(cone(z, 0, 108)[::-1], 2), HEAD+1024*a)
            self.assertEqual(int(cone(z, -128, 0)[::-1], 2), PROGRAM)
            self.assertEqual(int(cone(z, 80, 108)[::-1], 2), State(0, 0, 0, 0).port())

    def test_intervention_scalar(self):
        # Independent fixed-site implementation. Set one output on each
        # successor *after* reading its physical level. No packed sweeps.
        for a, r, s in product((0, 1), repeat=3):
            x = install(a)
            cells = list(map(int, cone(x, -128, 161)))
            levels, values = [], [amount(cone(x, 0, 33))]
            for t in range(1, 129):
                cells = [p ^ (q | u) for p, q, u in zip(cells, cells[1:], cells[2:])]
                j = 128-t
                if t in (1, 65):
                    levels.append(cells[j+9])
                    cells[j+9] = r if t == 1 else s
                raw = "".join(map(str, cells[j:j+33]))
                if t in (64, 128):
                    values.append(amount(raw))
                else:
                    self.assertNotEqual(raw[:9], MARKER)
            f = trial(a, r, s)
            self.assertEqual(tuple(levels), f.levels)
            self.assertEqual(tuple(values), f.amounts)
            self.assertEqual(f.applied, (r, s))
            self.assertEqual(f.amounts, (2*a, 2*a-r, 2*a-r-s))
            self.assertEqual(f.levels, (a, int(2*a != r)))
            self.assertEqual(f.reports, (3-2*a, 1+2*(2*a == r), 2*(2*a == r+s)))

    def test_reuse(self):
        for a, r in product((0, 1), repeat=2):
            g = trial(a, r)
            self.assertEqual(g, trial(a, r, int(2*a != r)))
            self.assertEqual(g.amounts[-1], 2*a-r-(2*a != r))
            self.assertEqual(trial(a), trial(a, a, a, "python"))
        self.assertEqual(trial(0, 1).levels, (0, 1))
        self.assertEqual(trial(0, 1).amounts, (0, -1, -2))

    def test_signed_dates_and_fixed_mask_obstruction(self):
        for a in (0, 1):
            for i in [*range(-64, 65), 10**40, -10**40]:
                self.assertEqual(command(state(a, i)), state(a, i+1))
            n = 10**42
            self.assertEqual(state(a, -32*n), State(0, 30*n, 16*n+2*a, 0))
            records = replay(a, -32, 65)
            self.assertEqual([(p.date, p.report) for p in records if p.report],
                             [(0, 3-2*a), (1, 3-2*a), (2, 2)])
            self.assertEqual([p.spend_c for p in records[32:34]], [a, a])
        for i, debit in ((0, 1), (32, 0)):
            q = state(1, i)
            self.assertEqual((q.a, q.b % 2, q.c-command(q).c), (0, 0, debit))

    def test_whole_rows_and_history_decoder(self):
        for i in (-3, -1, 0, 1, 2, 7):
            x, y = (install(a, i) for a in (0, 1))
            edge = 107 + 64*i
            self.assertEqual(x.data[-97:], y.data[-97:])
            self.assertNotEqual(x[edge-97], y[edge-97])
            for a, z in enumerate((x, y)):
                self.assertEqual(z.start+z.data.rindex("1"), edge)
                self.assertEqual(identify(edge, z.data[-98:]), (a, i))
                self.assertEqual(decode(z), state(a, i))
                q = install(a, i+1)
                lo = min(z.start-64, q.start)-155
                stop = edge+65
                _, (row,) = sample(z, [(64, lo, stop-lo)])
                self.assertEqual(row, cone(q, lo, stop))
        self.assertEqual(state(0, 2), state(1, 2))
        self.assertNotEqual(install(0, 2), install(1, 2))

    def test_backends_and_invalid(self):
        for a in (0, 1):
            self.assertEqual(install(a), install(a, backend="python"))
            self.assertEqual(replay(a, -1, 5), replay(a, -1, 5, "python"))
        with self.assertRaises(ValueError):
            decode(Row("000"))
        with self.assertRaises(ValueError):
            decode(Row("1"*98, 10))
        with self.assertRaises(ValueError):
            identify(108, install(0).data[-98:])
        with self.assertRaises(ValueError):
            command(State(0, 0, 0))
        with self.assertRaises(ValueError):
            install(2)
        with self.assertRaises(ValueError):
            trial(0, -1)
        with self.assertRaises(ValueError):
            replay(1, commands=-1)

    def test_two_parameters(self):
        for n, m in product((0, 1, 3, 10**40), (0, 1, 2, 5, 9, 10**42)):
            self.assertEqual(family_state(m, -32*n), State(0, 30*n, 16*n+2*m, 0))
            for i in (-32*n, -1, 0, 1, 2, 2*m):
                self.assertEqual(command(family_state(m, i)), family_state(m, i+1))
            wait = max(family_state(m, 2).events())
            self.assertLessEqual(2*max(0, m-1), wait)
            self.assertLessEqual(wait, 32*(max(0, m-1)//8+1))

    def test_later_markers_and_decoder(self):
        for m, start in ((0, 0), (1, 0), (2, -3), (3, 1), (9, -1)):
            events = family_state(m, 2).events()
            last = 2+max(events)
            history = family_replay(m, start, last+2-start)
            self.assertEqual([(r.date, r.report) for r in history if r.report],
                             [(i, family_state(m, i).tag()) for i in range(start, last+1)
                              if family_state(m, i).tag()])
            self.assertEqual(history[-3].report, 2)
            for i in (start, 2, last, last+2):
                x = family_install(m, i)
                self.assertEqual(family_decode(x), family_state(m, i))
                self.assertEqual(identify(x.start+len(x.data)-1, x.data[-98:]),
                                 (int(m != 0), i))
            if m == 9:
                self.assertEqual([p.date for p in history if p.report == 2], [32, 33, 34])
        self.assertEqual(family_replay(2, 1, 6, "python"), family_replay(2, 1, 6))
        for i in (1, 8):
            self.assertEqual(family_decode(family_install(2, i), "python"), family_state(2, i))
        with self.assertRaises(ValueError):
            family_install(-1)

    def test_common_large_program(self):
        for m in (2, 3):
            x = family_install(m)
            self.assertEqual(int(cone(x, -128, 0)[::-1], 2), LARGE)
            self.assertEqual(int(cone(x, 0, 108)[::-1], 2), HEAD+1024)
            for r, s in product((0, 1), repeat=2):
                outcome = family_trial(m, r, s)
                self.assertEqual(outcome.amounts, (2*m, 2*m-r, 2*m-r-s))
                self.assertEqual(outcome.levels, (1, 1))
                self.assertEqual(outcome.reports, (1, 1, 0))
            y = family_install(m, 1)
            lo = min(x.start-64, y.start)-155
            _, (observed,) = sample(x, [(64, lo, 172-lo)])
            self.assertEqual(observed, cone(y, lo, 172))

    def test_unit_pair(self):
        x, y = pair_install(0), pair_install(1)
        self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
        self.assertEqual([x.start+k for k, (p, q) in
                          enumerate(zip(x.data, y.data, strict=True)) if p != q], [18])
        for a, z in enumerate((x, y)):
            self.assertEqual(cone(z, 0, 11), MARKER+"01")
            self.assertEqual(int(cone(z, -128, 0)[::-1], 2), PAIR)
            self.assertEqual(pair_trial(a).levels, (1, a))
            self.assertEqual(pair_trial(a).amounts, (1+a, a, 0))
            for i in (-4, -1, 0, 1, 2, 9):
                p = pair_install(a, i)
                self.assertEqual(pair_decode(p), pair_state(a, i))
                self.assertEqual(pair_state(a, i+1), command(pair_state(a, i)))
            self.assertEqual(pair_state(a, -32), State(0, 30, 17+a, 0))
            records = pair_replay(a, -32, 36)
            self.assertEqual([(p.date, p.report) for p in records if p.report],
                             [(0, 1), (1, 3-2*a), (2, 2)])
        self.assertEqual(pair_replay(0, -2, 6, "python"), pair_replay(0, -2, 6))

    def test_single_gate_suppresses_event(self):
        windows = [(t, 0, 11) for t in range(1, 1025)]
        for a, flip in product((0, 1), (None, (1, 9))):
            _, data = sample(pair_install(a), windows, flip=flip)
            self.assertEqual([k for k, raw in enumerate(data, 1) if raw == MARKER+"00"],
                             [64] if a == 0 and flip is None else [])
            self.assertEqual(data[0][9], "1")  # A sample precedes its same-tick flip.
            self.assertEqual(int(data[64][9]), int(a or flip is not None))
        self.assertEqual(pair_trial(0, 0).amounts, (1, 1, 0))
        self.assertEqual(pair_trial(0, 0).levels, (1, 1))

    def test_pair_scalar_interventions(self):
        for a, r, s in product((0, 1), repeat=3):
            x = pair_install(a)
            cells = list(map(int, cone(x, -128, 185)))
            levels, decoded = [], []
            for t in range(1, 129):
                cells = [p ^ (q | u) for p, q, u in zip(cells, cells[1:], cells[2:])]
                j = 128-t
                if t in (1, 65):
                    levels.append(cells[j+9])
                    cells[j+9] = r if t == 1 else s
                if t in (64, 128):
                    raw = "".join(map(str, cells[j:j+57]))
                    decoded.append(amount(raw, pair=True))
            out = pair_trial(a, r, s)
            self.assertEqual(out.levels, (1, int(a or not r)))
            self.assertEqual(tuple(levels), out.levels)
            self.assertEqual(out.amounts[1:], tuple(decoded))
            self.assertEqual(out.amounts, (1+a, 1+a-r, 1+a-r-s))
            self.assertEqual(out.reports, (1, 1+2*(1+a == r), 2*(1+a == r+s)))
