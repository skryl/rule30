from itertools import product
from unittest import TestCase

from research.double.live_ladder.double_live_ladder import (Ladder, PERIOD, STROBE, State, front, install,
                                replay, step)
from research.general.orbits.orbits import sample


class LadderTest(TestCase):
    def test_lean_inputs_and_quiet_tail(self):
        # Length and residue of Two.Ladder.encoder.data as evaluated in Lean.
        for i, j, size, residue in (
            (0, 0, 5952, 8309483463800336500),
            (1, 2, 12896, 3744673112854911198),
            (2, 2, 15872, 6896572148070228231),
        ):
            row = install(i, j)
            self.assertEqual((len(row.data), int(row.data, 2) % 18446744073709551557),
                             (size, residue))
            self.assertEqual((row.start, row.left, row.right), (1-size, PERIOD, "0"))
            self.assertEqual(len(PERIOD), 155)
            end = 64*(3*i+2*j+6)
            _, bits = sample(row, [(t, 0, 1) for t in range(end, end+100)], "python")
            self.assertEqual("".join(bits), "1111111110"*10)

    def test_first_read_has_no_mass_parameter(self):
        for i, j in product(range(5), repeat=2):
            expected = State("drain", i, j)
            visits = front(install(i, j), "python")
            for v in visits:
                self.assertEqual(v.state, expected)
                self.assertEqual(v.alarm, expected.pc == "stop")
                if expected.pc == "drain":
                    self.assertEqual(v.sensor, expected.x == 0)
                if expected.pc.startswith("back"):
                    self.assertEqual(v.sensor, (expected.pc == "back1") ^ bool(expected.y))
                expected = step(expected)
            last = visits[-1]
            self.assertEqual(last.tick, 64*(2*i+j+2)+59)
            self.assertEqual(last.state, State("boost" if (i+j) % 2 else "stop", i+j, 0))

    def test_ray_columns_match_full_light_cone(self):
        for i, j in ((0, 0), (1, 0), (2, 3)):
            row = install(i, j)
            q = Ladder(row)
            taps = [q.tap(k) for k in range(13)]
            lo = taps[-1].site
            times = list(range(0, 3000, 53)) + [STROBE*k for k in range(9)]
            windows = [(t, t+lo, 1-lo) for t in sorted(times)]
            _, samples = sample(row, windows, "python")
            for (t, _, _), actual in zip(windows, samples):
                for k, tap in enumerate(taps):
                    self.assertEqual(tap.at(t), int(actual[tap.site-lo]))
                    self.assertEqual(tap.period, 4 << k)
                    self.assertNotEqual(tap.at(t), tap.at(t+STROBE*(1 << k)))

    def test_two_growing_rounds(self):
        for i, j in ((0, 1), (1, 0), (0, 3), (2, 1), (1, 2), (3, 0)):
            count = 2 if i+j == 1 else 1
            row = install(i, j)
            early, late = replay(row, count, "python")
            expected = early[-1].state
            prior, lo = early[-1].tick, 0
            turns, returns = [], []
            for v in late:
                self.assertEqual(v.state, expected)
                self.assertGreater(v.tick, prior)
                self.assertEqual((v.tick-prior) % STROBE, 0)
                self.assertEqual(v.flag, expected.pc in ("drain", "back1") and
                                 (expected.x if v.out else expected.y) == 0)
                if expected.pc == "boost":
                    self.assertGreater(v.level, lo)
                    self.assertLessEqual((v.tick-prior)//STROBE, 2 << (v.level+v.total+1))
                    lo = v.level
                else:
                    self.assertEqual(v.level, lo)
                    wait = (1 << lo)-2*v.total if expected.pc == "back0" and not expected.x else 1
                    self.assertEqual(v.tick-prior, wait*STROBE)
                if v.flag:
                    (turns if v.out else returns).append(v.state)
                prior, expected = v.tick, step(expected)
            totals = [i+j+2*a for a in range(1, count+1)]
            self.assertEqual(turns, [State("drain", 0, n) for n in totals])
            self.assertEqual(returns, [State("back1", n, 0) for n in totals])
        self.assertFalse(replay(install(1, 1), 2)[1])

    def test_gate_and_reverse_write_by_single_tick_updates(self):
        row = install(1, 0)
        ladder = Ladder(row)
        _, late = replay(row, 1)
        tap = ladder.tap(late[0].level)
        end = late[-1].tick
        reverse = next(v.tick for v in late if v.flag and v.out)
        self.assertEqual((late[0].tick, reverse, end), (272495, 274975, 294815))
        rays = [ladder.tap(i) for i in range(late[0].level+5)]
        lo = rays[-1].site
        # The one-sided moving update makes this suffix exact at all ticks.
        # Also flip only the newly written bit, one strobe after empty X.
        x = sum(row[j] << (j-lo) for j in range(lo, 1))
        y, bit = x, 1 << (tap.site-lo)
        visits = {v.tick: v for v in late}
        for t in range(end+STROBE+1):
            if t == reverse+STROBE:
                self.assertFalse(x & bit)
                y ^= bit
            if t in visits or t == end+STROBE:
                for ray in rays:
                    self.assertEqual((x >> (ray.site-lo)) & 1, ray.at(t))
                if t >= reverse+STROBE:
                    self.assertEqual((x ^ y) >> (tap.site-lo), 1)
                if t in visits:
                    self.assertEqual(bool(x & bit), visits[t].out)
            x ^= (x >> 1) | (x >> 2)
            y ^= (y >> 1) | (y >> 2)
        self.assertEqual([r.at(end) for r in rays[-4:]], [1, 1, 1, 0])

    def test_limits(self):
        with self.assertRaises(ValueError):
            install(-1, 0)
        with self.assertRaises(ValueError):
            replay(install(0, 1), -1)
        with self.assertRaises(ValueError):
            replay(install(1, 0), 2, max_level=10)
