from itertools import product
from unittest import TestCase
from unittest.mock import patch

from research.two_ray.overview.two_ray import State
from research.two_ray.overview.two_ray_columns import Orbit
from research.two_six.log.two_six_log import LimitError
from research.two_six.valve_alu.two_six_valve_alu import after
from research.two_six.valve_learn.two_six_valve_learn import Divider, Reader, boot, header, lanes, select, tick
from research.two_six.valve_loader.two_six_valve_loader import compile_row
from research.two_six.valve_pipe.two_six_valve_pipe import columns
from research.two_six.valve_track.two_six_valve_track import boot as reference_boot


class SixValveLearnTest(TestCase):
    def test_boolean_chain(self):
        for n in range(8):
            for regs in product((0, 1), repeat=n):
                before = sum(x << j for j, x in enumerate(regs))
                self.assertEqual(tick(regs, 0), (regs, 0))
                for b in (0, 1):
                    out, carry = tick(regs, b)
                    self.assertEqual(before+b, sum(x << j for j, x in enumerate(out+(carry,))))

    def test_all_short_antiperiods(self):
        for level in range(4):
            for w in product((0, 1), repeat=1 << level):
                cycle = w+tuple(1-x for x in w)
                regs = (0,)*level
                for t in range(1, 2*len(cycle)+1):
                    before = regs
                    bit = cycle[t % len(cycle)]
                    regs, hit = tick(regs, bit == cycle[0])
                    self.assertEqual(bool(hit), t % len(cycle) == 0)
                    if hit:
                        self.assertFalse(tick(before, bit != cycle[0])[1])

    def test_column_feed_matches_gates(self):
        row = compile_row((("incX", 0),), State(0, 0, 0))
        track = Reader(row)
        for i in range(10):
            j = track.discover()
            self.assertEqual(track.row, after(row, track.now))
            detector = Divider(j, i, track.row.read(j))
            r = track.row
            regs = (0,)*i
            for size in (17, 1, 33, 145, 2000):
                cols = columns(r, size+1)
                first = None
                for t in range(1, size+1):
                    r = after(r, 1)
                    regs, carry = tick(regs, detector.anchor == r.read(j))
                    if carry and first is None:
                        first = t
                self.assertEqual(detector.first(cols, size), first)
                self.assertEqual(detector.advance(cols, size), bool(carry))
                self.assertEqual(detector.state, sum(x << k for k, x in enumerate(regs)))

    def test_same_boot_launch_and_ready_dates(self):
        for op, flag in [(("incX", 0), 0), (("halt",), 1)]:
            row = compile_row((op,), State(0, 0, 0))
            old, v = reference_boot(row, 22)
            expected, output = header(old, v)
            with patch.object(Orbit, "column", side_effect=AssertionError), \
                    patch("research.two_six.valve_track.two_six_valve_track.find", side_effect=AssertionError), \
                    patch("research.two_six.valve_track.two_six_valve_track.stream", side_effect=AssertionError), \
                    patch("research.two_six.valve_pipe.two_six_valve_pipe.listen", side_effect=AssertionError):
                track, u = boot(row, 22)
                port, actual = header(track, u)
            self.assertFalse(hasattr(u.port, "ref"))
            self.assertEqual((port.now, port.row, actual), (expected.now, expected.row, output))
            self.assertEqual(actual[1], flag)
            self.assertEqual(track.sites, old.sites)
            self.assertEqual((track.now, track.probes), (old.now, old.probes))
            self.assertEqual(len(track.jobs), len(old.jobs))
            prior = (0,)*15
            for a, b in zip(track.jobs, old.jobs):
                self.assertEqual((a.release, a.launch, a.accepted), (b.release, b.launch, b.accepted))
                self.assertEqual(a.positions[8:], b.positions[7:])
                for i in range(max(0, a.protected-2), a.protected):
                    self.assertEqual(a.positions[i % 8], prior[i % 8])
                self.assertTrue(all(x <= y for x, y in zip(prior, a.positions)))
                prior = a.positions

    def test_lane_rotation(self):
        for n in range(1, 40):
            taps = tuple(2*j+3 for j in range(n))
            sites = lanes(taps, 0, 0)
            for j in range(max(0, n-8), n):
                self.assertEqual(sites[j % 8], taps[j])

    def test_invalid(self):
        with self.assertRaises(LimitError):
            boot(compile_row((("halt",),), State(0, 0, 0)), 12)
        with self.assertRaises(ValueError):
            Divider(0, -1, 1)
        with self.assertRaises(ValueError):
            select(5, 3)
