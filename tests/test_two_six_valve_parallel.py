from itertools import product
from random import Random
from unittest import TestCase
from unittest.mock import patch

from research.two_ray.overview.two_ray import State
from research.two_six.valve_learn.two_six_valve_learn import boot, header
from research.two_six.valve_loader.two_six_valve_loader import compile_row
from research.two_six.valve_parallel.two_six_valve_parallel import Divider, Line, experiment, sweep, tick


class SixValveParallelTest(TestCase):
    def test_all_short_event_streams(self):
        for level in range(6):
            for events in range(1 << 10):
                state = Line()
                count = hits = 0
                for t in range(10):
                    e = (events >> t) & 1
                    count += e
                    state, out = tick(level, state, e)
                    self.assertEqual(out, bool(e and count % (1 << level) == 0))
                    hits |= out << t
                self.assertEqual(sweep(level, Line(), events, 10), (state, hits))

    def test_single_update_for_arbitrary_states(self):
        for level in range(4):
            for regs in product(range(1 << level), repeat=3):
                line = Line(*regs)
                for e in (0, 1):
                    self.assertEqual(sweep(level, line, e, 1), tick(level, line, e))

    def test_stress_round_trip(self):
        rng = Random(304)
        for level in (1, 2, 4, 7, 10, 14, 26):
            state = Line()
            count = 0
            for n in (1, 19, 512, 30003):
                for block in ((1 << n)-1, 0, rng.getrandbits(n)):
                    before = state
                    hits = 0
                    for t in range(n):
                        e = (block >> t) & 1
                        count += e
                        state, out = tick(level, state, e)
                        self.assertEqual(out, bool(e and count % (1 << level) == 0))
                        hits |= out << t
                    self.assertEqual(sweep(level, before, block, n), (state, hits))

    def test_on_real_seed(self):
        for k in (0, 1, 4, 7, 10):
            for stop in (False, True):
                _, total = experiment(k, 17045, stop)
                self.assertEqual(total, 17045 >> (k+1))

    def test_scanner_warm_and_writer(self):
        for op, alarm in [(("incX", 0), 0), (("halt",), 1)]:
            row = compile_row((op,), State(0, 0, 0))
            track, u = boot(row, 22)
            expected = header(track, u)
            with patch("research.two_six.valve_learn.two_six_valve_learn.Divider", Divider), \
                    patch("research.two_six.valve_learn.two_six_valve_learn.select", side_effect=AssertionError):
                replacement, v = boot(row, 22)
                measured = header(replacement, v)
            self.assertEqual(replacement.jobs, track.jobs)
            self.assertEqual(replacement.sites, track.sites)
            self.assertEqual((replacement.now, replacement.probes), (track.now, track.probes))
            self.assertEqual(measured, expected)
            self.assertEqual(measured[1][1], alarm)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            Divider(0, -1, 1)
        with self.assertRaises(ValueError):
            sweep(3, Line(), 0, 0)
