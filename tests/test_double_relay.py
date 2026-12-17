from itertools import product
from unittest import TestCase

from research.double.counter.double_counter import CLOCK, MARKER, State
from research.double_relay.overview.double_relay import (CARRY, COMPLETED, HEAD, LARGE, PAIR, PROGRAM, RETURNED, STEER,
                          Carry, alt_current, alt_install, alt_pass, alt_replay, amount,
                          amount_b, bits_current, bits_input, bits_install, bits_replay,
                          bypass_code, bypass_current, bypass_replay, bypass_seed, bypass_seed_current,
                          bypass_seed_replay, bypass_symbols, bypass_times, carry_command, carry_decode,
                          carry_install, carry_replay, carry_state, carry_trial,
                          choice_current, choice_decode, choice_indexed, choice_install,
                          choice_position, choice_replay, command, decode,
                          family_decode, family_install, family_replay,
                          family_state, family_trial, ferry_current, ferry_install,
                          ferry_replay, identify, install, loop_current, loop_install,
                          loop_pass, loop_replay,
                          pair_decode, pair_install, pair_replay, pair_state,
                          pair_trial, rate_current, rate_install, rate_pass, rate_replay,
                          replay, ruler_current, ruler_install, ruler_library, ruler_mark, ruler_replay,
                          scale_current, scale_install, scale_replay, state, steer_command, steer_decode,
                          steer_install, steer_replay, steer_state, steer_trial, trial)
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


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

    def test_carry_branch(self):
        x, y = carry_install(0), carry_install(1)
        self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
        self.assertEqual([x.start+k for k, (p, q) in
                          enumerate(zip(x.data, y.data, strict=True)) if p != q], [18])
        self.assertEqual(int(cone(x, -256, -128)[::-1], 2), CARRY)
        self.assertEqual(carry_state(0, 2), Carry(State(14, -1, 0, 0), True))
        self.assertEqual(carry_state(1, 2), Carry(State(14, -1, 0, 0), False))
        self.assertEqual(carry_trial(0).amounts, ((0, 1), (0, 0), (-1, 0), (0, -1), (-1, -2)))
        self.assertEqual(carry_trial(1).amounts, ((0, 2), (0, 1), (-1, 0), (-2, -1), (-3, -1)))
        for a in (0, 1):
            path = carry_replay(a, -32, 66)
            self.assertEqual([(r.date, r.report) for r in path if r.report],
                             [(0, 1), (1, 1), (2, 2)] if a else [(0, 1), (1, 3), (2, 2), (3, 1)])
            self.assertEqual([r.spend_b for r in path[32:36]], [0, 1, 2*a-1, 1])
            self.assertEqual([r.spend_c for r in path[32:36]], [1, a, 1, 1-a])
            for date in (-10**32, *range(-33, 36), 10**32):
                self.assertEqual(carry_command(carry_state(a, date)), carry_state(a, date+1))
            for date in (-3, 0, 1, 2, 3, 4, 5, 12):
                row = carry_install(a, date)
                self.assertEqual(carry_decode(row), carry_state(a, date))
                nxt = carry_install(a, date+1)
                lo = min(row.start-64, nxt.start)-155
                stop = 172+64*date
                _, (observed,) = sample(row, [(64, lo, stop-lo)])
                self.assertEqual(observed, cone(nxt, lo, stop))
        self.assertEqual(carry_replay(0, 0, 6, "python"), carry_replay(0, 0, 6))

    def test_carry_event(self):
        self.assertEqual(RETURNED, MARKER+"01101")
        windows = [(t, 0, 14) for t in range(1025)]
        for a, flip in product((0, 1), (None, (65, 9))):
            _, data = sample(carry_install(a), windows, flip=flip)
            self.assertEqual([i for i, raw in enumerate(data) if raw == RETURNED],
                             [192] if a == 0 and flip is None else [])
        _, data = sample(carry_install(0, -32), [(t, 0, 14) for t in range(2451)])
        self.assertEqual([k for k, raw in enumerate(data) if raw == RETURNED], [2048+192])

    def test_carry_interventions_scalar(self):
        def step(cells):
            return [p ^ (q | u) for p, q, u in zip(cells, cells[1:], cells[2:])]

        def read(cells, start):
            raw = "".join(map(str, cells[start:start+76]))
            return amount_b(raw), amount(raw, pair=True)

        for a, (s, u) in product((0, 1), ((0, 0), (0, 1), (1, 0))):
            cells = list(map(int, cone(carry_install(a), -256, 332)))
            values = [read(cells, 256)]
            for t in range(1, 257):
                cells = step(cells)
                j = 256-t
                if t == 65:
                    self.assertEqual(cells[j+9], a)
                    cells[j+9] = s
                if t == 193 and s == 0:
                    self.assertEqual(cells[j+9], 1-a)
                    cells[j+9] = u
                if t == 128:
                    self.assertEqual((cells[j+20], cells[j+26]), (s, 1-s))
                    for site in (20, 26):
                        other = cells.copy()
                        other[j+site] ^= 1
                        self.assertEqual(read(other, j), read(cells, j))
                        for _ in range(64):
                            other = step(other)
                        self.assertEqual(read(other, j-64)[0], -2*(1-s))
                if t % 64 == 0:
                    values.append(read(cells, j))
                else:
                    self.assertNotEqual("".join(map(str, cells[j:j+9])), MARKER)
            out = carry_trial(a, s, u)
            self.assertEqual(tuple(values), out.amounts)
            self.assertEqual(values[2:], [(-1, a-s), (-2*s, a-s-1), (-2*s-1, a-s-1-u)])
            self.assertEqual(out.fourth, u)

    def test_steer_branch(self):
        x, y = steer_install(0), steer_install(1)
        self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
        self.assertEqual([x.start+k for k, (p, q) in
                          enumerate(zip(x.data, y.data, strict=True)) if p != q], [18])
        self.assertEqual(int(cone(x, -256, -128)[::-1], 2), STEER)
        for a in (0, 1):
            path = steer_replay(a, -32, 66)
            reports = [(0, 1), (1, 1), (2, 2)] if a else [(0, 1), (1, 3), (2, 2), (3, 1), (4, 2)]
            self.assertEqual([(r.date, r.report) for r in path if r.report], reports)
            self.assertEqual([r.spend_b for r in path[32:36]], [0, 1, 2*a-1, 1])
            self.assertEqual([r.spend_c for r in path[32:36]], [1, a, 1, a-1])
            for date in (-10**32, *range(-33, 36), 10**32):
                self.assertEqual(steer_command(steer_state(a, date)), steer_state(a, date+1))
            for date in (-3, 0, 1, 2, 3, 4, 5, 12):
                row = steer_install(a, date)
                self.assertEqual(steer_decode(row), steer_state(a, date))
                nxt = steer_install(a, date+1)
                lo = min(row.start-64, nxt.start)-155
                stop = 172+64*date
                _, (observed,) = sample(row, [(64, lo, stop-lo)])
                self.assertEqual(observed, cone(nxt, lo, stop))
                self.assertEqual(cone(row, 64*date-192, stop), cone(carry_install(a, date), 64*date-192, stop))
        self.assertEqual(steer_replay(0, 0, 6, "python"), steer_replay(0, 0, 6))

    def test_steer_veto(self):
        self.assertEqual(COMPLETED, MARKER+"101110")
        windows = [(t, 0, 15) for t in range(1025)]
        x = steer_install(0)
        for flip in (None, (65, 9), (128, 26), (192, 19), (193, 9)):
            _, data = sample(x, windows, flip=flip)
            self.assertEqual([k for k, raw in enumerate(data) if raw == COMPLETED],
                             [256] if flip is None else [])
        for bit in (0, 1):
            _, data = sample(steer_install(bit, -32), [(t, 0, 15) for t in range(2451)])
            self.assertEqual([k for k, raw in enumerate(data) if raw == COMPLETED],
                             [] if bit else [2048+256])
        _, (alternate,) = sample(x, [(192, 0, 76)], flip=(128, 26))
        self.assertEqual(amount_b(alternate), -2)

    def test_steer_scalar(self):
        # Independent scalar computation including the entire 256-cell
        # left clock suffix susceptible to these single-cell perturbations.
        selected = [(0, 0, d, u) for d, u in product((0, 1), repeat=2)]
        for a, s, d, u in selected+[(0, 1, 0, 1), (1, 1, 0, 1)]:
            x = steer_install(a)
            cells = list(map(int, cone(x, -512, 332)))
            amounts = []
            for t in range(257):
                j = 512-t
                if t == 65:
                    self.assertEqual(cells[j+9], a)
                    cells[j+9] = s
                if t == 192 and s == 0:
                    self.assertEqual(cells[j+19], 0)
                    cells[j+19] = d
                if t == 193:
                    self.assertEqual(cells[j+9], 1)
                    cells[j+9] = u
                raw = "".join(map(str, cells[j:j+76]))
                if t % 64 == 0:
                    amounts.append((amount_b(raw), amount(raw, pair=True)))
                else:
                    self.assertFalse(raw.startswith(MARKER))
                self.assertEqual(raw.startswith(COMPLETED), t == 256 and not s and not d and bool(u))
                if t != 256:
                    cells = [p ^ (q | r) for p, q, r in zip(cells, cells[1:], cells[2:])]
            self.assertEqual("".join(map(str, cells[:256])), cone(CLOCK, -256, 0))
            out = steer_trial(a, s, u, down=d)
            self.assertEqual(out, steer_trial(a, s, u, "python", down=d))
            self.assertEqual(out.amounts, tuple(amounts))
            self.assertEqual(out.amounts[3], (-2*s, a-s-1))
            self.assertEqual(out.amounts[4], (-1-2*s, a-s-1+(1-s)*u*(1-2*d)))
        for params in (dict(bit=1, second=0), dict(bit=1, down=1),
                       dict(bit=0, second=1, fourth=0), dict(bit=0, down=2)):
            with self.assertRaises(ValueError):
                steer_trial(**params)

    def test_choice_local_instructions(self):
        # Independent ordinary two-counter interpreter. The arity of a
        # table entry distinguishes INC from DECJZ.
        table = {
            "entryX": (1, "testX"), "entryY": (0, "testY"),
            "testX": (0, "spareX+", "spareX0"), "testY": (1, "spareY+", "spareY0"),
            "spareX+": (1, "otherX+", "sink"), "spareX0": (1, "otherX0", "sink"),
            "spareY+": (0, "otherY+", "sink"), "spareY0": (0, "otherY0", "sink"),
            "otherX+": (1, "entryY", "entryY"), "otherX0": (1, "entryX", "stop"),
            "otherY+": (0, "entryX", "entryX"), "otherY0": (0, "entryY", "sink"),
        }
        for (x, y), g in product(((0, 0), (1, 2), (2, 1), (2, 2)), (0, 1)):
            row = choice_install(x, y, g)
            self.assertEqual(row.data[:-102], choice_install(x, y, 1-g).data[:-102])
            marked = choice_indexed(x, y, g)
            self.assertEqual(marked.data[:len(row.data)], row.data)
            self.assertEqual(marked.data[len(row.data):].count("1"), 1)
            trace = choice_replay(row)
            self.assertEqual(choice_replay(marked), trace)
            b = marked.start+len(marked.data)+1040*max(x, y)+8
            ticks = [1040*k+s for k in range(max(x, y)+1) for s in (0, 5, 6, 7)]
            ticks.append(1040*max(x, y)+8)
            _, crops = sample(marked, [(t, -b, 2*b+1) for t in ticks])
            current = iter(choice_current(Row(raw, -b)) for raw in crops)
            self.assertEqual(len(trace.passes), max(x, y)+1)
            pc, q = "entry"+"XY"[g], [x, y]
            for k, visit in enumerate(trace.passes):
                self.assertEqual((visit.tick, visit.x_live, visit.y_live), (1040*k, k < x, k < y))
                c = visit.center
                lo, hi = c-1520*(c//480)-13, c+560*(c//480)+76
                windows = [(visit.tick+s, lo, hi-lo) for s in (0, 5, 6, 7)]
                _, snapshots = sample(row, windows)
                for i, (raw, label) in enumerate(zip(snapshots, visit.labels, strict=True)):
                    self.assertEqual(next(current), (4*k+i, pc, *q))
                    self.assertEqual(label, pc)
                    # Discard the entire exterior of the proved crop.
                    self.assertEqual(choice_decode(Row(raw, lo), c), (pc, *q))
                    reg, *targets = table[pc]
                    if len(targets) == 1:
                        q[reg] += 1
                        pc = targets[0]
                    elif q[reg]:
                        q[reg] -= 1
                        pc = targets[0]
                    else:
                        pc = targets[1]
            self.assertEqual(next(current), (4*(max(x, y)+1), pc, 0, 0))
            self.assertEqual(q, [0, 0])
            self.assertEqual(pc == "stop", x < y or (x == y and g == x % 2))
            total = (len(row.data)-102)//72
            self.assertEqual(trace.hits, (13*total+4,) if pc == "stop" else ())

    def test_choice_two_independent_edits(self):
        for (x, y), g in product(((1, 2), (2, 1), (2, 2)), (0, 1)):
            row = choice_install(x, y, g)
            plain = choice_replay(row)
            for k, late in product(range(max(x, y)), (0, 1)):
                changed = choice_replay(row, (k, late))
                self.assertEqual(plain.passes[:k], changed.passes[:k])
                opposite = x == y or (late and k+1 == max(x, y))
                self.assertEqual(bool(changed.hits), bool(plain.hits) ^ opposite)
                for i, (p, q) in enumerate(zip(plain.passes, changed.passes, strict=True)):
                    self.assertEqual((p.x_live, p.y_live), (q.x_live, q.y_live))
                    if i == k:
                        self.assertEqual(q.selector, p.selector ^ (1-late))
                        self.assertEqual(q.labels[0], p.labels[0])
                        expected = (1-p.y_live if q.selector else p.x_live) ^ late
                        self.assertEqual(q.output, expected)
                        self.assertEqual(changed.passes[i+1].selector, expected)
                    if i > k and x == y:
                        self.assertNotEqual(q.selector, p.selector)

    def test_choice_single_cell_alignment(self):
        # Independent detector stream via the orbit sampler. The only
        # change is one physical bit at the specified time and coordinate.
        pattern = f"{0x1c94c45ffcb049e330aaaaaaaaaaaaaaaaa:0137b}"[::-1]
        row = choice_install(2, 2)
        end = 13*((len(row.data)-102)//72)+27
        for k, late in product(range(2), (0, 1)):
            run = choice_replay(row, (k, late))
            c = run.passes[k].center
            flip = (1040*k+(524 if late else 4), c+(-168 if late else 72))
            _, data = sample(row, [(t, -64, 137) for t in range(end+1)], flip=flip)
            self.assertEqual(tuple(t for t, raw in enumerate(data) if raw == pattern), run.hits)
        for args in ((-1, 0), (0, -1), (1, 1, 2)):
            with self.assertRaises(ValueError):
                choice_install(*args)
        for edit in ((0, 2), (-1, 0), (2, 0)):
            with self.assertRaises(ValueError):
                choice_replay(row, edit)

    def test_choice_position_every_tick(self):
        # Use only a symmetric crop, at different finite bounds. Every
        # intermediate tick through the decision must be rejected.
        for g in (0, 1):
            row = choice_indexed(1, 1, g)
            b = row.start+len(row.data)-1
            z = int(cone(row, -b-2*1048, b+1)[::-1], 2)
            observed = {}
            for t in range(1049):
                limit = b+t
                raw = f"{z >> (2*(1048-t)):0{2*limit+1}b}"[::-1]
                crop = Row(raw, -limit)
                self.assertEqual(choice_position(crop), (-row.start//66, t))
                q = choice_current(crop)
                if q is not None:
                    observed[t] = q
                z ^= (z >> 1) | (z >> 2)
            self.assertEqual(list(observed), [0, 5, 6, 7, 1040, 1045, 1046, 1047, 1048])
            self.assertEqual([q[0] for q in observed.values()], list(range(9)))
            self.assertEqual(observed[1048], (8, "stop" if g else "sink", 0, 0))
            self.assertEqual(choice_current(row, "python"), observed[0])
            for late in (0, 1):
                self.assertEqual(bool(choice_replay(row, (0, late)).hits), not g)
        for invalid in (Row("000"), Row("11"), Row("11", right="1"), choice_install(1, 2)):
            with self.assertRaises(ValueError):
                choice_current(invalid)

    def check_ferry(self, x, y, g, trace, reverse=None):
        # A separate literal two-counter interpreter. The intervention
        # changes only the selected label on an equal-amount pay row.
        table = {
            "firstX": (0, "secondX+", "secondX0"), "firstY": (1, "secondY+", "secondY0"),
            "secondX+": (1, "firstY", "payY"), "secondY+": (0, "firstX", "payX"),
            "secondX0": (1, "payX", "stop"), "secondY0": (0, "payY", "sink"),
            "payX": (0, "moveX"), "payY": (1, "moveY"),
            "moveX": (1, "payX", "stop"), "moveY": (0, "payY", "sink"),
        }
        registers, label = [x, y], "first"+"XY"[g]
        for visit in trace.visits:
            if visit.tick == reverse:
                self.assertEqual(registers[0], registers[1])
                label = {"payX": "payY", "payY": "payX"}[label]
            self.assertEqual(visit[1:], (label, *registers))
            if label in ("stop", "sink"):
                self.assertEqual(visit, trace.visits[-1])
                break
            reg, *targets = table[label]
            if len(targets) == 1:
                registers[reg] += 1
                label = targets[0]
            elif registers[reg]:
                registers[reg] -= 1
                label = targets[0]
            else:
                label = targets[1]
        self.assertIn(label, ("stop", "sink"))
        self.assertEqual(trace.visits[-1].tick, 1040*max(x, y)+8)
        self.assertEqual(sum(registers), abs(x-y))
        self.assertEqual(len(trace.hits), int(label == "stop"))

    def test_ferry_all_instructions(self):
        for (x, y), g in product(((0, 0), (1, 1), (0, 1), (1, 0), (2, 4), (4, 2)), (0, 1)):
            row = ferry_install(x, y, g)
            m = -row.start//66
            self.assertEqual(m, 176*(x+y)+12)
            self.assertEqual(len(row.data), 84*m+139)
            other = ferry_install(x, y, 1-g)
            self.assertEqual(row.data[:72*m], other.data[:72*m])
            self.assertEqual(row.data[72*m+102:], other.data[72*m+102:])
            trace = ferry_replay(row)
            self.check_ferry(x, y, g, trace)
            self.assertEqual(trace.hits, (13*m+4,) if x < y or (x == y and g == x % 2) else ())
        row = ferry_install(0, 1)
        self.assertEqual(ferry_replay(row), ferry_replay(row, backend="python"))

    def test_ferry_balanced_redirect(self):
        for x, y, g in ((0, 3, 1), (4, 1, 0), (1, 6, 0)):
            row = ferry_install(x, y, g)
            m = -row.start//66
            q = (abs(x-y)-1)//2
            k = min(x, y)+q
            t, i = 1040*k+524, 6*m-480*k-168
            plain, alternate = ferry_replay(row), ferry_replay(row, k)
            self.check_ferry(x, y, g, plain)
            self.check_ferry(x, y, g, alternate, t)
            self.assertEqual(sorted(plain.hits+alternate.hits), [13*m+4])
            for a, b in zip(plain.visits, alternate.visits, strict=True):
                if a.tick < t:
                    self.assertEqual(a, b)
                else:
                    self.assertNotEqual(a.label, b.label)
                    self.assertEqual((a.x, a.y), (b.y, b.x))
                    if a.tick == t:
                        self.assertEqual((a.x, a.y), (q, q))
            # Independently sample the literal single-cell experiment.
            # The crop starts and ends at fixed absolute coordinates.
            bound = 18*m+138+1040*max(x, y)+8
            ticks = [t, t+1, t+515, t+516, 1040*max(x, y)+8]
            windows = [(u, -bound, 2*bound+1) for u in ticks]
            _, normal = sample(row, windows)
            _, changed = sample(row, windows, flip=(t, i))
            # sample reports tick t immediately before its edit.
            self.assertEqual(normal[0], changed[0])
            j = i+bound
            raw = changed[0]
            changed[0] = raw[:j]+str(1-int(raw[j]))+raw[j+1:]
            _, (after,) = sample(Row(changed[0], -bound), [(1, 1-bound, 2*bound-1)])
            self.assertEqual(after, changed[1][1:-1])
            for trace, data in ((plain, normal), (alternate, changed)):
                expected = {v.tick: v[1:] for v in trace.visits}
                for u, raw in zip(ticks, data):
                    self.assertEqual(ferry_current(Row(raw, -bound)), expected.get(u))

    def test_ferry_invalid(self):
        for args in ((-1, 0), (0, -1), (1, 1, 2)):
            with self.assertRaises(ValueError):
                ferry_install(*args)
        for k in (-1, 0, 2):
            with self.assertRaises(ValueError):
                ferry_replay(ferry_install(1, 2), k)

    def check_scale(self, x, y, g, trace, reverse=None):
        table = {
            "firstX": (0, "secondX+", "secondX0"), "firstY": (1, "secondY+", "secondY0"),
            "secondX+": (1, "firstY", "payY"), "secondY+": (0, "firstX", "payX"),
            "secondX0": (1, "payX", "stop"), "secondY0": (0, "payY", "sink"),
            "payX": (0, "moveX"), "payY": (1, "moveY"),
            "moveX": (1, "payX", "branch"), "moveY": (0, "payY", "branch"),
            "branch": (0, "copy", "takeY"), "copy": (1, "takeX"),
            "takeX": (0, "copy", "stop"), "takeY": (1, "twice", "sink"),
            "twice": (0, "again"), "again": (0, "takeY"),
        }
        registers, label = [x, y], "first"+"XY"[g]
        d = abs(x-y)
        for i, visit in enumerate(trace.visits):
            if visit.tick == reverse:
                self.assertEqual(registers[0], registers[1])
                label = {"payX": "payY", "payY": "payX"}[label]
            self.assertEqual(visit[1:], (label, *registers))
            if label == "branch":
                self.assertEqual(visit.tick, 1040*max(x, y)+4)
                self.assertEqual(len(trace.visits)-i-1, 2*d+1 if visit.x else 3*d+2)
            if label in ("stop", "sink"):
                self.assertEqual(visit, trace.visits[-1])
                break
            reg, *targets = table[label]
            if len(targets) == 1:
                registers[reg] += 1
                label = targets[0]
            elif registers[reg]:
                registers[reg] -= 1
                label = targets[0]
            else:
                label = targets[1]
        self.assertIn(label, ("stop", "sink"))
        self.assertEqual(trace.visits[-1].tick, 1040*(max(x, y)+d)+8)
        self.assertEqual(registers, [0, d] if label == "stop" else [2*d, 0])
        self.assertEqual(len(trace.hits), int(label == "stop"))

    def test_scale_instructions(self):
        for x, y, g in ((0, 0, 0), (0, 0, 1), (1, 1, 0), (2, 2, 1), (1, 0, 0),
                        (0, 1, 1), (2, 3, 0), (3, 1, 1)):
            row = scale_install(x, y, g)
            self.assertEqual(choice_position(row), (352*max(x, y)+12, 0))
            trace = scale_replay(row)
            self.check_scale(x, y, g, trace)
            halt = x < y or x == y and g == x % 2
            self.assertEqual(trace.hits, (13*(-row.start//66)+4,) if halt else ())
        with self.assertRaises(ValueError):
            scale_replay(scale_install(1, 1), flip=True)
        with self.assertRaises(ValueError):
            scale_install(-1, 0)

    def test_scale_shared_zero_branch(self):
        for x, y, g in ((1, 4, 0), (3, 0, 1)):
            row = scale_install(x, y, g)
            m = -row.start//66
            k = min(x, y)+1
            first = 1040*k+524
            branch = 1040*max(x, y)+4
            plain = scale_replay(row)
            routed = scale_replay(row, k)
            flipped = scale_replay(row, flip=True)
            self.check_scale(x, y, g, plain)
            self.check_scale(x, y, g, routed, first)
            self.assertEqual(sum((t.hits for t in (plain, routed)), ()), (13*m+4,))
            self.assertEqual(flipped.hits, routed.hits)
            self.assertEqual([v for v in flipped.visits if v.tick <= branch],
                             [v for v in plain.visits if v.tick <= branch])
            self.assertEqual([v for v in flipped.visits if v.tick > branch],
                             [v for v in routed.visits if v.tick > branch])
            # A separate run for each isolated change. The command bit
            # remains the same after reversing only the second zero wire.
            c = 6*m-480*max(x, y)
            b = 18*m+138+1040*(max(x, y)+3)+8
            ticks = [branch, branch+1, branch+520, branch+521, branch+1036,
                     1040*(max(x, y)+3)+8]
            windows = [(t, -b, 2*b+1) for t in ticks]
            for change, trace in ((None, plain), ((first, 6*m-480*k-168), routed),
                                  ((branch, c+72), flipped)):
                _, cells = sample(row, windows, flip=change)
                expected = {v.tick: v[1:] for v in trace.visits}
                for t, raw in zip(ticks, cells):
                    self.assertEqual(scale_current(Row(raw, -b)), expected.get(t))
                test = Row(cells[0], -b)
                self.assertEqual(test[c+72], expected[branch][1] == 0)
                self.assertEqual(test[c+74], test[c+72])
                if change == (branch, c+72):
                    j = c+72+b
                    edited = Row(test.data[:j]+str(1-test[c+72])+test.data[j+1:], -b)
                    self.assertEqual(scale_current(edited), scale_current(test))

    def check_loop(self, x, y, g, trace, controls=(), *, alternate=False):
        # A literal INC / DECJZ interpreter. Build each orientation
        # independently of the normalization clock and unary decoder.
        table = {
            "branch": (0, "raiseX", "pull"), "pull": (1, "raiseY", "sink"),
            "twice": (0, "outY"), "relief2": (0, "backY", "sink"),
            "debit2": (0, "refundY", "sink"),
        }
        for i, a, b, end in ((0, "X", "Y", "stop"), (1, "Y", "X", "sink")):
            table.update({
                "first"+a: (i, "second"+a+"+", "second"+a+"0"),
                "second"+a+"+": (1-i, "first"+b, "pay"+b),
                "second"+a+"0": (1-i, "pay"+a, end),
                "pay"+a: (i, "collect"+a),
                "collect"+a: (1-i, "pay"+a, "branch"),
                "raise"+a: (1-i, "twice" if i else "outX"),
                "out"+a: (i, "raise"+a, "relief"+a),
                "relief"+a: (1-i, "relief2" if i else "backX", "sink"),
                "back"+a: (1-i, "debit2" if i else "refundX", "crossStart"+a),
                "refund"+a: (i, "back"+a),
                "crossStart"+a: (i, "give"+a, end),
                "give"+a: (1-i, "cross"+a),
                "cross"+a: (i, "give"+a, "branch" if alternate else "homeStart"+a),
                "homeStart"+a: (1-i, "keep"+a, "sink"),
                "keep"+a: (i, "home"+a),
                "home"+a: (1-i, "keep"+a, "branch"),
            })
        registers, label = [x, y], "first"+"XY"[g]
        d = w = abs(x-y)
        n = max(x, y)+2*d*d
        edits = {1040*k+(1040 if alternate else 524) for k in controls}
        prev = -1
        for visit in trace.visits:
            self.assertLess(prev, visit.tick)
            self.assertLessEqual(visit.tick-prev, 1040)
            prev = visit.tick
            if visit.tick in edits:
                self.assertEqual(registers[0], registers[1])
                self.assertIn(label[:-1], ("give", "keep"))
                label = label[:-1]+("X" if label[-1] == "Y" else "Y")
                edits.remove(visit.tick)
            self.assertEqual(visit[1:], (label, *registers))
            if label == "branch":
                self.assertEqual(visit.tick, 1040*(n-2*w*w)+4)
                self.assertIn(registers, ([0, w], [w, 0]))
                w -= 1
            if label in ("stop", "sink"):
                self.assertEqual(visit, trace.visits[-1])
                break
            reg, *targets = table[label]
            if len(targets) == 1:
                registers[reg] += 1
                label = targets[0]
            elif registers[reg]:
                registers[reg] -= 1
                label = targets[0]
            else:
                label = targets[1]
        self.assertEqual((edits, w, registers), (set(), 0, [0, 0]))
        self.assertIn(label, ("stop", "sink"))
        self.assertEqual(trace.visits[-1].tick, 1040*n+8)
        self.assertEqual(bool(trace.hits), label == "stop")

    def test_loop_instructions(self):
        for x, y, g in ((0, 0, 0), (1, 1, 0), (1, 1, 1), (2, 1, 0), (0, 1, 1),
                        (1, 3, 0), (3, 1, 1)):
            row = loop_install(x, y, g)
            self.assertEqual(loop_current(row), ("first"+"XY"[g], x, y))
            m = 176*(x+y+2*(x-y)**2)+12
            self.assertEqual(choice_position(row), (m, 0))
            trace = loop_replay(row)
            self.check_loop(x, y, g, trace)
            halt = x < y or (x == y and g == x % 2)
            self.assertEqual(trace.hits, (13*m+4,) if halt else ())

    def test_loop_composed_changes(self):
        row = loop_install(0, 2)
        m = -row.start//66
        passes = [loop_pass(0, 2, 0, late) for late in (0, 1)]
        self.assertEqual(passes, [6, 7])
        for controls in [passes[:1], passes[1:], passes]:
            trace = loop_replay(row, controls)
            self.check_loop(0, 2, 0, trace, controls)
            self.assertEqual(trace.hits, () if len(controls) == 1 else (13*m+4,))
            branches = [(v.x, v.y) for v in trace.visits if v.label == "branch"]
            self.assertEqual(branches, [(2, 0), (0, 1) if len(controls) == 1 else (1, 0)])

    def test_loop_nonzero_balance(self):
        # Flip one physical site with both amounts one. Read the three
        # later occurrences of the shared test, their actual wires,
        # and each copy versus doubling result just before its return.
        row = loop_install(0, 4)
        m, n = -row.start//66, 36
        b = 18*m+138+1040*n+8
        self.assertEqual([loop_pass(0, 4, q, late) for q in (1, 0) for late in (0, 1)],
                         [13, 16, 32, 33])
        k = 13
        t, i = 1040*k+524, 6*m-480*k-168
        later = [(w, 1040*(n-2*w*w)+4) for w in (3, 2, 1)]
        ticks = [t, t+1, t+515, t+516, *(s for w, j in later for s in (j, j+1040*w))]
        windows = [(u, -b, 2*b+1) for u in ticks]
        normal = None
        for toggle in (False, True):
            _, data = sample(row, windows, flip=(t, i) if toggle else None)
            if toggle:
                self.assertEqual(data[0], normal)
                a = data[0]
                data[0] = a[:b+i]+str(1-int(a[b+i]))+a[b+i+1:]
            else:
                normal = data[0]
            self.assertEqual(loop_current(Row(data[0], -b)), ("giveY" if toggle else "giveX", 1, 1))
            self.assertIsNone(loop_current(Row(data[1], -b)))
            self.assertIsNone(loop_current(Row(data[2], -b)))
            self.assertEqual(loop_current(Row(data[3], -b)),
                             ("crossY", 2, 1) if toggle else ("crossX", 1, 2))
            for a, (w, j) in enumerate(later):
                test = Row(data[4+2*a], -b)
                c = 6*m-480*(j//1040)
                self.assertEqual((test[c+72], test[c+74]), (toggle, toggle))
                self.assertEqual(loop_current(test), ("branch", 0, w) if toggle else ("branch", w, 0))
                self.assertEqual(loop_current(Row(data[5+2*a], -b)),
                                 ("reliefY", 2*w, 0) if toggle else ("reliefX", 0, w))

    def test_loop_invalid(self):
        for args in ((0, -1), (-1, 0), (0, 0, 2)):
            with self.assertRaises(ValueError):
                loop_install(*args)
        for args in ((0, 1, 0, 0), (0, 2, 1, 0), (0, 2, -1, 0), (0, 2, 0, 2)):
            with self.assertRaises(ValueError):
                loop_pass(*args)
        row = loop_install(0, 1)
        for controls in ((-1,), (0, 0), (0,), (4,)):
            with self.assertRaises(ValueError):
                loop_replay(row, controls)

    def test_alternating_physical_branches(self):
        for x, y, g in ((0, 0, 0), (1, 1, 0), (1, 1, 1), (2, 1, 1),
                        (1, 3, 0), (2, 0, 0), (0, 3, 1)):
            row = alt_install(x, y, g)
            m, d = -row.start//66, abs(x-y)
            self.assertEqual(choice_position(row), (176*(x+y+2*d*d)+12, 0))
            trace = alt_replay(row)
            self.check_loop(x, y, g, trace, alternate=True)
            tests = [v for v in trace.visits if v.label == "branch"]
            self.assertEqual([v.x == 0 for v in tests], [(y < x) ^ (i%2) for i in range(d)])
            halt = ((y < x) == (d-1)%2) if d else g == x%2
            self.assertEqual(trace.hits, (13*m+4,) if halt else ())
            if d:
                # Probe both physical wires. The final opcode of each
                # normalizing transfer is the only extra turn.
                windows = []
                n = max(x, y)+2*d*d
                for k in range(min(x, y)+1, n):
                    c = 6*m-480*k
                    windows.extend(((1040*k+4, c+72, 3), (1040*k+524, c-252, 1)))
                _, data = sample(row, windows)
                for k in range(min(x, y)+1, n):
                    tap, turn = data[:2]
                    data = data[2:]
                    self.assertEqual(int(turn), n-k in {2*w*w+1 for w in range(1, d)})
                    for v in tests:
                        if v.tick == 1040*k+4:
                            self.assertEqual((int(tap[0]), int(tap[2])), (v.x == 0, v.x == 0))

    def test_alternating_causal_wire(self):
        row = alt_install(0, 2)
        m = -row.start//66
        # X=2 at the initial common test. Reversing only the output
        # there keeps the decoded test, chooses double and changes
        # the next test. Compare the whole suffix to the mirror input.
        normal = alt_replay(row)
        mirrored = alt_replay(alt_install(2, 0))
        forced = alt_replay(row, [2])
        t = 1040*2+4
        i = 6*m-480*2+72
        self.assertEqual([v for v in forced.visits if v.tick <= t],
                         [v for v in normal.visits if v.tick <= t])
        self.assertEqual([v for v in forced.visits if v.tick > t],
                         [v for v in mirrored.visits if v.tick > t])
        self.assertEqual(normal.hits, ())
        self.assertEqual(forced.hits, (13*m+4,))
        self.assertIn((t+1040*2, "reliefY", 4, 0), forced.visits)
        self.assertIn((1040*8+4, "branch", 1, 0), forced.visits)
        b = 18*m+138+1040*10+8
        ticks = [t, t+1, t+520, t+521, t+1036, t+2080, 1040*8+4, 1040*10+8]
        _, rows = sample(row, [(u, -b, 2*b+1) for u in ticks], flip=(t, i))
        edited = rows[0]
        self.assertEqual(edited[b+i:b+i+3:2], "00")
        rows[0] = edited[:b+i]+"1"+edited[b+i+1:]
        expected = {v.tick: v[1:] for v in forced.visits}
        for u, raw in zip(ticks, rows, strict=True):
            self.assertEqual(alt_current(Row(raw, -b)), expected.get(u))

    def test_alternating_balanced_give(self):
        # Two equal nonzero registers at the next INC, reached by
        # changing only the selector on the preceding launch.
        row = alt_install(0, 4)
        m, n = -row.start//66, 36
        b = 18*m+138+1040*n+8
        k = alt_pass(0, 4, 1)
        self.assertEqual(k, 14)
        t, i = 1040*k+4, 6*m-480*k+72
        ticks = [t+1036, t+2076, 1040*18+4, 1040*28+4, 1040*34+4, 1040*n+8]
        for f in (0, 1):
            _, data = sample(row, [(u, -b, 2*b+1) for u in ticks], flip=(t, i) if f else None)
            seen = [alt_current(Row(raw, -b)) for raw in data]
            self.assertEqual(seen[0], ("giveY" if f else "giveX", 1, 1))
            self.assertEqual(seen[1], ("crossY", 2, 1) if f else ("crossX", 1, 2))
            self.assertEqual(seen[2:5], [("branch", 3, 0), ("branch", 0, 2), ("branch", 1, 0)]
                             if f else [("branch", 0, 3), ("branch", 2, 0), ("branch", 0, 1)])
            self.assertEqual(seen[5], ("stop" if f else "sink", 0, 0))
        for controls in ((-1,), (2, 2), (0,), (3,), (4,)):
            with self.assertRaises(ValueError):
                alt_replay(alt_install(0, 1), controls)

    def check_rate(self, x, y, g, trace, settings=()):
        # Registers are changed by literal INC or DECJZ instructions.
        # Only the selected add label can be overridden.
        table = {
            "branch": (0, "skipX", "other"), "other": (1, "skipY", "sink"),
            "skip3": (1, "startY", "sink"), "debit3": (1, "addY", "sink"),
            "pay3": (1, "collectY"), "add3": (1, "pullX"),
        }
        for i, a, b, end in ((0, "X", "Y", "stop"), (1, "Y", "X", "sink")):
            table.update({
                "first"+a: (i, "second"+a+"+", "second"+a+"0"),
                "second"+a+"+": (1-i, "first"+b, "pay"+b),
                "second"+a+"0": (1-i, "pay"+a, end),
                "pay"+a: (i, "pay2"+a),
                "pay2"+a: (i, "pay3" if i else "collectX"),
                "collect"+a: (1-i, "pay"+a, "branch"),
                "skip"+a: (i, "skip3" if i else "startX", "sink"),
                "start"+a: (i, "debit"+a, end),
                "pull"+a: (i, "debit"+a, "branch"),
                "debit"+a: (i, "debit3" if i else "addX", "sink"),
                "add"+a: (1-i, "add2"+a),
                "add2"+a: (1-i, "pullY" if i else "add3"),
            })
        registers, label = [x, y], "first"+"XY"[g]
        d = w = abs(x-y)
        n = max(x, y)+d*(d+1)//2
        writes = {1040*k+524: v for k, v in settings}
        prev = -1
        for visit in trace.visits:
            self.assertLess(prev, visit.tick)
            self.assertLessEqual(visit.tick-prev, 1040)
            prev = visit.tick
            if visit.tick in writes:
                self.assertEqual(3*registers[0], 2*registers[1])
                self.assertIn(label, ("addX", "addY"))
                label = "addX" if writes.pop(visit.tick) else "addY"
            self.assertEqual(visit[1:], (label, *registers))
            if label == "branch":
                self.assertEqual(visit.tick, 1040*(n-w*(w+1)//2)+4)
                self.assertIn(registers, ([0, 3*w], [2*w, 0]))
                w -= 1
            if label in ("stop", "sink"):
                self.assertEqual(visit, trace.visits[-1])
                break
            reg, *targets = table[label]
            if len(targets) == 1:
                registers[reg] += 1
                label = targets[0]
            elif registers[reg]:
                registers[reg] -= 1
                label = targets[0]
            else:
                label = targets[1]
        self.assertEqual((writes, w, registers), ({}, 0, [0, 0]))
        self.assertIn(label, ("stop", "sink"))
        self.assertEqual(trace.visits[-1].tick, 1040*n+8)
        self.assertEqual(bool(trace.hits), label == "stop")

    def test_rate_program(self):
        for x, y, g in ((0, 0, 1), (1, 1, 1), (2, 2, 1), (1, 0, 0), (0, 1, 0),
                        (2, 4, 1), (4, 1, 1)):
            row = rate_install(x, y, g)
            m, d = -row.start//66, abs(x-y)
            self.assertEqual(m, 176*(x+y+d*(d+1)//2)+12)
            self.assertEqual(rate_current(row), ("first"+"XY"[g], x, y))
            trace = rate_replay(row)
            self.check_rate(x, y, g, trace)
            tests = [v for v in trace.visits if v.label == "branch"]
            self.assertEqual([v.x == 0 for v in tests], [(y < x) ^ (i%2) for i in range(d)])
            halt = ((y < x) == (d-1)%2) if d else g == x%2
            self.assertEqual(trace.hits, (13*m+4,) if halt else ())

    def test_rate_independent_assignments(self):
        row = rate_install(0, 4)
        m = -row.start//66
        self.assertEqual([rate_pass(0, 4, q) for q in (1, 0)], [6, 12])
        for a, b in product((0, 1), repeat=2):
            settings = [(6, a), (12, b)]
            trace = rate_replay(row, settings)
            self.check_rate(0, 4, 0, trace, settings)
            self.assertIn((6764, "addX" if a else "addY", 2, 3), trace.visits)
            self.assertIn((13004, "addX" if b else "addY", 0, 0), trace.visits)
            self.assertEqual([(v.x, v.y) for v in trace.visits if v.label == "branch"],
                             [(8, 0), (0, 9) if a else (6, 0),
                              (4, 0) if a else (0, 6), (0, 3) if b else (2, 0)])
            self.assertEqual(trace.hits, () if b else (13*m+4,))

    def test_rate_literal_flip(self):
        row = rate_install(0, 4)
        m = -row.start//66
        b = 18*m+138+1040*14+8
        t, i = 6764, 6*m-480*6-168
        ticks = [t, t+1, t+2, t+515, t+516, 8324, 11444, 13524, 14568]
        windows = [(u, -b, 2*b+1) for u in ticks]
        for f in (0, 1):
            _, data = sample(row, windows, flip=(t, i) if f else None)
            self.assertEqual(data[0][b+i], "1")
            if f:
                data[0] = data[0][:b+i]+"0"+data[0][b+i+1:]
            seen = [rate_current(Row(raw, -b)) for raw in data]
            self.assertEqual(seen[:5], [("addY", 2, 3), ("add2Y", 3, 3), None,
                                        None, ("pullY", 4, 3)] if f else
                             [("addX", 2, 3), ("add2X", 2, 4), ("add3", 2, 5),
                              None, ("pullX", 2, 6)])
            self.assertEqual(seen[5:], [("branch", 6, 0), ("branch", 0, 6),
                                        ("branch", 2, 0), ("stop", 0, 0)] if f else
                             [("branch", 0, 9), ("branch", 4, 0),
                              ("branch", 0, 3), ("sink", 0, 0)])
            for j in (5, 6, 7):
                c = 6*m-480*(ticks[j]//1040)
                self.assertEqual(data[j][b+c+72:b+c+75:2], "11" if seen[j][1] == 0 else "00")

    def test_rate_invalid(self):
        with self.assertRaises(ValueError):
            rate_install(-1, 0)
        for args in ((0, 1, 0), (0, 2, 1), (0, 2, -1)):
            with self.assertRaises(ValueError):
                rate_pass(*args)
        row = rate_install(0, 2)
        for writes in ([(0, 1)], [(-1, 0)], [(3, 2)], [(3, 0), (3, 1)], [(5, 1)]):
            with self.assertRaises(ValueError):
                rate_replay(row, writes)

    def test_bits_language(self):
        for n in range(1, 9):
            for digits in product("01", repeat=n):
                word = "".join(digits)
                x, y = bits_input(word, 123)
                self.assertEqual(min(x, y), 123)
                d = abs(x-y)
                self.assertEqual(d.bit_length(), n)
                g = int(y < x)
                seen = ""
                while d:
                    seen += str(g)
                    g ^= d % 2
                    d //= 2
                self.assertEqual(seen, word)

    def check_bits(self, x, y, g, trace):
        # Independent instruction trace, without the physical stage decoder.
        registers, visits = [x, y], []

        def step(pc, i, delta=-1):
            visits.append((pc, *registers))
            before = registers[i]
            registers[i] = max(0, before+delta)
            return before

        d = w = abs(x-y)
        n = max(x, y)+2*d
        for i in range(min(x, y)+1):
            a = "XY"[g]
            nonzero = step("first"+a, g)
            step("second"+a+("+" if nonzero else "0"), 1-g)
            if i < min(x, y):
                g ^= 1
        if d:
            g = int(y < x)
            a = "XY"[g]
            for _ in range(d):
                step("pay"+a, g, 1)
                step("pay2"+a, g, 1)
                if g:
                    step("pay3", 1, 1)
                step("collect"+a, 1-g)
        while w:
            a = "XY"[g]
            self.assertEqual(registers, [0, 3*w] if g else [2*w, 0])
            step("branch", 0)
            if g:
                step("other", 1)
            for i in range((w+1)//2):
                if i:
                    step("scan"+a, g)
                step("take"+a, g)
                if g:
                    step("take3", 1)
                if not step("pair"+a, g):
                    if step("check"+a, 1-g):
                        step("replace"+a, 1-g, 1)
                        g ^= 1
                        step("collect"+"XY"[g], 1-g)
                    break
                step("debit"+a, g)
                if g:
                    step("debit3", 1)
                step("add"+a, 1-g, 1)
                step("add2"+a, 1-g, 1)
                if not g:
                    step("add3", 1, 1)
            if w % 2 == 0:
                step("scan"+a, g)
                while step("back"+a, 1-g):
                    step("undo"+a, 1-g)
                    if not g:
                        step("undo3", 1)
                    step("put"+a, g, 1)
                    step("put2"+a, g, 1)
                    if g:
                        step("put3", 1, 1)
                step("collect"+a, 1-g)
            w //= 2
        visits.append(("sink" if g else "stop", 0, 0))
        self.assertEqual([v[1:] for v in trace.visits], visits)
        ticks = [v.tick for v in trace.visits]
        self.assertEqual((ticks[0], ticks[-1]), (0, 1040*n+8))
        self.assertTrue(all(0 < q-p <= 1040 for p, q in zip(ticks, ticks[1:])))
        self.assertEqual([v.tick for v in trace.visits if v.label == "branch"],
                         [1040*(n-2*(d >> i))+4 for i in range(d.bit_length())])
        self.assertEqual(bool(trace.hits), not g)

    def test_bits_program(self):
        for x, y, g in ((0, 0, 1), (1, 1, 1), (1, 0, 0), (1, 3, 1), (4, 1, 1),
                        (0, 4, 0), (5, 0, 1)):
            with self.subTest(x=x, y=y, g=g):
                row = bits_install(x, y, g)
                d, m = abs(x-y), -row.start//66
                self.assertEqual(m, 176*(x+y+2*d)+12)
                self.assertEqual(bits_current(row), ("first"+"XY"[g], x, y))
                trace = bits_replay(row)
                self.check_bits(x, y, g, trace)
                result = ((y < x) ^ ((d.bit_count()-1) % 2)) if d else (g ^ x%2)
                self.assertEqual(trace.hits, () if result else (13*m+4,))

    def test_bits_physical(self):
        self.assertEqual(bits_input("011"), (0, 5))
        row = bits_install(*bits_input("011"))
        m, n = -row.start//66, 15
        b = 18*m+138+1040*n+8
        t, i = 5204, 6*m-480*5+72
        ticks = [t, t+1, t+2, t+1036, 11444, 13524, 15608]
        for f in (0, 1):
            trace = bits_replay(row, (5,) if f else ())
            self.assertEqual(trace.hits, (13*m+4,) if f else ())
            self.assertEqual([(v.x, v.y) for v in trace.visits if v.label == "branch"],
                             [(10, 0), (4, 0), (2, 0)] if f else [(10, 0), (0, 6), (0, 3)])
            _, data = sample(row, [(u, -b, 2*b+1) for u in ticks], flip=(t, i) if f else None)
            self.assertEqual(data[0][b+i:b+i+3:2], "00")
            if f:
                data[0] = data[0][:b+i]+"1"+data[0][b+i+1:]
            expected = {v.tick: v[1:] for v in trace.visits}
            self.assertEqual([bits_current(Row(raw, -b)) for raw in data],
                             [expected.get(u) for u in ticks])
            for j in (4, 5):
                c = 6*m-480*(ticks[j]//1040)
                self.assertEqual(data[j][b+c+72:b+c+75:2], "00" if f else "11")
        forced = bits_replay(row, (5, 11))
        self.assertEqual([(v.x, v.y) for v in forced.visits if v.label == "branch"],
                         [(10, 0), (4, 0), (0, 3)])
        self.assertEqual(forced.hits, ())

    def test_bits_invalid(self):
        for value in ("", "021", None, 1):
            with self.assertRaises(ValueError):
                bits_input(value)
        with self.assertRaises(ValueError):
            bits_input("1", -1)
        with self.assertRaises(ValueError):
            bits_install(0, -1)
        row = bits_install(0, 1)
        for controls in ((-1,), (1, 1), (0,), (2,), (5,)):
            with self.assertRaises(ValueError):
                bits_replay(row, controls)

    def test_ruler_background(self):
        # Every partial XOR is correct, independently of any program input.
        parity = 0
        for h in range(1, 4097):
            parity ^= ruler_mark(h)
            self.assertEqual(parity, (((h+1)//2).bit_count()-1) % 2)
        self.assertEqual(ruler_library(ruler_install(0, 0)), ())
        self.assertNotEqual(ruler_install(0, 4), bits_install(0, 4))
        for x, y, g in ((0, 0, 0), (1, 1, 1), (1, 2, 1), (0, 4, 0), (5, 1, 1)):
            row = ruler_install(x, y, g)
            self.assertEqual(ruler_current(row), ("first"+"XY"[g], x, y))
            trace = ruler_replay(row)
            self.check_bits(x, y, g, trace)
            self.assertEqual(trace, bits_replay(bits_install(x, y, g)))

    def test_ruler_one_orbit(self):
        row = ruler_install(0, 8)
        m = -row.start//66
        entries = ruler_library(row)
        self.assertEqual([e.word for e in entries],
                         ["0000", "010", "110", "100", "000", "10", "00", "0"])
        self.assertEqual([e.groups for e in entries], list(range(8, 0, -1)))
        self.assertEqual(entries[0][1:3], (8324, 21648))
        self.assertEqual({e.word for e in entries[1:]},
                         {"".join(p)+"0" for n in range(3) for p in product("01", repeat=n)})
        self.assertEqual([e.word for e in ruler_library(ruler_install(8, 0))],
                         ["".join(str(1-int(v)) for v in e.word) for e in entries])

        # One uninterrupted sampling call. Every smaller group count is
        # a legal shared instruction, including those skipped by halving 8.
        b = 18*m+138+1040*24+8
        windows = [(e.tick, -b, 2*b+1) for e in entries]
        for edit in (False, True):
            _, data = sample(row, windows, flip=(8324, 21648) if edit else None)
            for i, (raw, e) in enumerate(zip(data, entries, strict=True)):
                g = int(e.word[0]) ^ (edit and i > 0)
                self.assertEqual(raw[b+e.selector_site:b+e.selector_site+3:2], str(g)*2)
                if edit and i == 0:
                    raw = raw[:b+21648]+"1"+raw[b+21649:]
                observed = ruler_current(Row(raw, -b), restart=e.groups)
                self.assertEqual(observed, ("branch", 0, 3*e.groups) if g else
                                 ("branch", 2*e.groups, 0))

    def test_ruler_restart(self):
        row = ruler_install(0, 4)
        m = -row.start//66
        for flip in (False, True):
            suffix = ruler_replay(row, (4,) if flip else (), restart=3)
            self.assertEqual(suffix.hits, () if flip else (13*m+4,))
            self.assertEqual([v[1:] for v in suffix.visits if v.label == "branch"],
                             [("branch", 6, 0), ("branch", 0, 3)] if flip else
                             [("branch", 0, 9), ("branch", 2, 0)])
            # Compare every instruction and its exact relative time with
            # the ordinary fresh input. Both include intermediate phases.
            fresh = bits_replay(bits_install(*bits_input("01" if flip else "10")))
            expected = [(v.tick+3120, *v[1:]) for v in fresh.visits if v.tick >= 3120]
            self.assertEqual(list(suffix.visits), expected)
            self.assertEqual(suffix.visits[0].tick, 6240)
        self.assertEqual(ruler_replay(row, restart=4).visits,
                         tuple(v for v in ruler_replay(row).visits if v.tick >= 4160))

    def test_ruler_invalid(self):
        with self.assertRaises(ValueError):
            ruler_install(-1, 0)
        with self.assertRaises(ValueError):
            ruler_mark(-1)
        row = ruler_install(0, 2)
        for w in (-1, 0, 3):
            with self.assertRaises(ValueError):
                ruler_replay(row, restart=w)
        with self.assertRaises(ValueError):
            ruler_current(row, restart=1)
        for controls in ((0,), (1,), (3,), (6,), (2, 2)):
            with self.assertRaises(ValueError):
                ruler_replay(row, controls)

    def check_bypass(self, d, g, trace):
        # Independent instruction interpreter starting on the common test.
        # No stage, decoding, marker or division calculations enter this loop.
        registers = [0, 3*d] if g else [2*d, 0]
        seen = []

        def step(pc, i, inc=False):
            seen.append((pc, *registers))
            value = registers[i]
            registers[i] += 1 if inc else -int(value > 0)
            return value

        single = False
        while True:
            a = "XY"[g]
            if single:
                step("single", 1)
            elif not step("branch", 0):
                step("other", 1)
            while True:
                if not single:
                    step("take"+a, g)
                    if g:
                        step("take3", 1)
                if not step("unitPair" if single else "pair"+a, g):
                    if not step("check"+a, 1-g):
                        seen.append(("sink" if g else "stop", *registers))
                        self.assertEqual(registers, [0, 0])
                        self.assertEqual([v[1:] for v in trace.visits], seen)
                        self.assertEqual(bool(trace.hits), not g)
                        self.assertEqual(trace.visits[-1].tick, 2080*d+4)
                        self.assertTrue(all(0 < b.tick-a.tick <= 1040 for a, b in
                                            zip(trace.visits, trace.visits[1:])))
                        return
                    step("replace"+a, 1-g, True)
                    single, g = False, 1-g
                    step("collect"+"XY"[g], 1-g)
                    break
                if single:
                    step("supply", 0, True)
                    step("supply2", 0, True)
                else:
                    step("debit"+a, g)
                    if g:
                        step("debit3", 1)
                    step("add"+a, 1-g, True)
                    step("add2"+a, 1-g, True)
                    if not g:
                        step("add3", 1, True)
                if not step("single" if single else "scan"+a, g):
                    while step("back"+a, 1-g):
                        step("undo"+a, 1-g)
                        if not g:
                            step("undo3", 1)
                        step("put"+a, g, True)
                        if not g:
                            step("put2", 0, True)
                    single = bool(g)
                    if not g:
                        step("collectX", 1)
                    break

    def test_bypass_pair(self):
        for x, y, g in ((0, 0, 1), (1, 1, 1), (3, 1, 0), (1, 4, 1)):
            row = ruler_install(x, y, g)
            self.assertEqual(bypass_current(row), ("first"+"XY"[g], x, y))
            ordinary = bypass_replay(row)
            if x == y:
                self.assertEqual(ordinary, ruler_replay(row))
                continue
            t = 1040*max(x, y)+4
            edited = bypass_replay(row, flip=True)
            self.assertEqual([v for v in ordinary.visits if v.tick <= t],
                             [v for v in edited.visits if v.tick <= t])
            self.assertEqual(ordinary.visits[-1].tick, edited.visits[-1].tick)
            self.assertNotEqual(ordinary.hits, edited.hits)
            for e, trace in enumerate((ordinary, edited)):
                side = (y < x) ^ e
                d = abs(x-y)
                seed = bypass_seed_replay(bypass_seed(d, side))
                self.check_bypass(d, side, seed)
                self.assertEqual([(v.tick-t, *v[1:]) for v in trace.visits if v.tick > t],
                                 list(seed.visits[1:]))

    def test_bypass_seed(self):
        d = 6
        zero, one = (bypass_seed(d, e) for e in (0, 1))
        self.assertEqual((zero.left, zero.right, zero.start), ("10", "0", -216124))
        self.assertEqual((one.left, one.right, one.start), (zero.left, zero.right, zero.start))
        self.assertEqual([i+one.start for i, (a, b) in
                          enumerate(zip(zero.data, one.data, strict=True)) if a != b], [16272])
        for e, row in enumerate((zero, one)):
            self.assertEqual(choice_position(row), (3180, 6244))
            trace = bypass_seed_replay(row)
            self.check_bypass(d, e, trace)
            self.assertEqual(trace.hits, (35100,) if e else ())
            seen = {v.tick: v[1:] for v in trace.visits}
            self.assertEqual(seen[0], ("branch", 0, 18) if e else ("branch", 12, 0))
            self.assertEqual(seen[6236], ("single", 0, 3) if e else ("collectX", 6, 0))
            self.assertEqual(seen.get(6240), None if e else ("branch", 6, 0))
            self.assertEqual(seen[10400], ("branch", 2, 0) if e else ("branch", 0, 3))
            ticks = (0, 1, 2, 3, 5, 6, 7, 520, 1035, 1036, 6236, 6240, 10400, 12484)
            b = 18*3180+138+6244+max(ticks)
            _, raw = sample(row, [(t, -b, 2*b+1) for t in ticks])
            self.assertEqual([bypass_seed_current(Row(z, -b)) for z in raw],
                             [seen.get(t) for t in ticks])
            # The untouched data site at t=0 is still zero in both cases.
            self.assertEqual(raw[0][b+16272:b+16275:2], str(e)+"0")
            for t in (6240, 10400):
                site = 16272-480*(t//1040)
                self.assertEqual(raw[ticks.index(t)][b+site:b+site+3:2],
                                 str(e ^ (t == 10400))*2)

    def test_bypass_multiple_rounds(self):
        d = 12
        for e in (0, 1):
            row = bypass_seed(d, e)
            m, age = choice_position(row)
            visits = {}
            # Exact halves 6 and 3 both bypass. The odd remainder rejoins at 1.
            for w in (6, 3, 1):
                t = 2080*(d-w)
                visits[t-4] = (("single", 0, w) if e else ("collectX", 2*w, 0)) if w > 1 else (
                    ("collectX", 2, 0) if e else ("collectY", 0, 3))
                visits[t] = (None if e else ("branch", 2*w, 0)) if w > 1 else (
                    ("branch", 2, 0) if e else ("branch", 0, 3))
            b = 18*m+138+age+max(visits)
            _, rows = sample(row, [(t, -b, 2*b+1) for t in visits])
            self.assertEqual([bypass_seed_current(Row(r, -b)) for r in rows],
                             list(visits.values()))

    def test_bypass_invalid(self):
        for d, e in ((0, 0), (-1, 1), (1, 2)):
            with self.assertRaises(ValueError):
                bypass_seed(d, e)
        row = ruler_install(0, 0)
        with self.assertRaises(ValueError):
            bypass_replay(row, flip=True)
        with self.assertRaises(ValueError):
            bypass_seed_current(row)
        with self.assertRaises(ValueError):
            bypass_seed_replay(row)

    def test_bypass_code(self):
        for n in range(9):
            for digits in product("01", repeat=n):
                word = "".join(digits)
                d = bypass_code(word, 7)
                self.assertTrue(7*8**n <= d < 8**(n+1))
                for e in (0, 1):
                    # Independent division loop with a fresh side and amount.
                    w, g, single = d, e, False
                    visits = []
                    while True:
                        if not single:
                            visits.append(2080*(d-w))
                        if w == 7:
                            break
                        single = g and w % 2 == 0
                        g ^= w % 2
                        w //= 2
                    self.assertEqual(g, e)
                    self.assertEqual(len(visits), 1+2*n+word.count(str(1-e)))
                    self.assertEqual(tuple(visits), bypass_times(word, e, 7))

    def test_bypass_wires(self):
        for b in (0, 1):
            d = bypass_code(str(b))
            row = bypass_seed(d, 0)
            m, age = choice_position(row)
            j = 6*m-480*d+72
            for e in (0, 1):
                i = j-row.start
                seed = Row(row.data[:i]+str(e)+row.data[i+1:], row.start, row.left)
                self.assertEqual(bypass_symbols(seed), ((14560, j-6720, int(b == e), b),))
                # Compare wire-based scheduling with actual current instructions.
                times = [2080*(d-(d >> i)) for i in range(4)]
                bound = 18*m+138+age+times[-1]
                _, rows = sample(seed, [(t, -bound, 2*bound+1) for t in times])
                pcs = [bypass_seed_current(Row(data, -bound)) for data in rows]
                self.assertEqual([t for t, q in zip(times, pcs) if q],
                                 list(bypass_times(str(b), e)))
                self.assertTrue(all(q is None or q[0] == "branch" for q in pcs))
                self.assertEqual(pcs[-1], ("branch", 0, 3) if e else ("branch", 2, 0))

    def test_bypass_code_invalid(self):
        for args in (("021",), (None,), ("", 0)):
            with self.assertRaises(ValueError):
                bypass_code(*args)
        with self.assertRaises(ValueError):
            bypass_times("01", -1)
        seed = bypass_seed(2)
        self.assertEqual(bypass_symbols(seed, 2), ())
        for tail in (1, -2, 4):
            with self.assertRaises(ValueError):
                bypass_symbols(seed, tail)
