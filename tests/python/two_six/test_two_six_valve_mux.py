from unittest import TestCase
from unittest.mock import patch

from research.two_ray.overview.two_ray import State
from research.two_ray.overview.two_ray_columns import Orbit
from research.two_six.log.two_six_log import LimitError
from research.two_six.valve_alu.two_six_valve_alu import after
from research.two_six.valve_loader.two_six_valve_loader import boot as direct, compile_row
from research.two_six.valve_mux.two_six_valve_mux import Panel, Tracker, boot, header, listen, matches, skew
from research.two_six.valve_pipe.two_six_valve_pipe import columns, snapshot


class SixValveMuxTest(TestCase):
    def test_virtual_slots(self):
        slots = skew(400)
        self.assertEqual(slots[:10], (0, 1, 2, 3, 4, 5, 7, 8, 9, 12))
        for i, d in enumerate(slots):
            self.assertLessEqual(d, 2*i)
            if i < 12 or i % 32 == 0:
                self.assertEqual(skew(i)[i], d)
            if i:
                self.assertGreater(d, slots[i-1])
            if i >= 2:
                for y in slots[i+1:]:
                    self.assertNotEqual((y-d) % (1 << i), 0)

    def test_scalar_ports_last_period_and_walker_order(self):
        track = Tracker(compile_row((("incX", 0),), State(0, 0, 0)))
        peak = 0
        for i in range(11):
            track.find(i)
            line = Panel(track.phases)
            period = 1 << i
            row = track.row
            hits = []
            visits = []
            for t in range(period+1):
                served = []

                def read(j):
                    served.append(j)
                    return row.read(track.sites[j])

                if line.tick(1, read):
                    hits.append(t)
                assignments = {j for j in line.ports if j is not None}
                peak = max(peak, len(served))
                self.assertEqual(sorted(assignments), served)
                self.assertLessEqual(len(served), 4)
                visits.append(assignments)
                row = after(row, 1)
            self.assertEqual(hits, [period] if i else [0, 1])
            last = period
            for j in range(2, i):
                t = period-(1 << j)-i+skew(i)[j]//2
                self.assertIn(j, visits[t])
                self.assertLess(t, last)
                self.assertGreater(track.sites[j], track.sites[j-1])
                last = t
        self.assertEqual(peak, 4)

    def test_scalar_writer_and_batched_carry(self):
        row = compile_row((("halt",),), State(0, 0, 0))
        track = Tracker(row)
        track.find(8)
        phase = track.phases
        track.find(14)
        i = len(phase)
        n = 1024
        tr = columns(track.row, n+i+1)
        targets = ((), (1,), (0, 0, 0), tuple(track.row.read(d) for d in track.sites[i:]))
        for target in targets:
            line = Panel(phase)
            got = 0
            for t in range(n+i):
                def read(j):
                    return (tr[track.sites[j]] >> t) & 1

                start = tuple(read(j+i) for j in range(len(target))) == target
                if line.tick(start, read):
                    self.assertGreaterEqual(t, i)
                    got |= 1 << (t-i)
            expected, _ = matches(tr, track.sites, phase, target, n)
            self.assertEqual(got, expected)
            for size in (1, 3, 37):
                carry = (0, 0)
                packed = 0
                for t in range(0, n, size):
                    valid, carry = matches([c >> t for c in tr], track.sites, phase,
                                           target, min(n-t, size), carry)
                    packed |= valid << t
                self.assertEqual(packed, got)
            if got:
                offset, out = listen(track.row, track.sites, phase, target, 5)
                self.assertEqual(offset, (got & -got).bit_length()-1)
                self.assertEqual(snapshot(out.cols, out.local), snapshot(tr, offset))

    def test_same_startup_and_header(self):
        for op, ready, bit in [(("incX", 0), 5267, 0), (("halt",), 5429, 1)]:
            row = compile_row((op,), State(0, 0, 0))
            baseline, old = direct(row, 22)
            with patch.object(Orbit, "column", side_effect=AssertionError), \
                    patch("research.two_six.valve_loader.two_six_valve_loader.initial", side_effect=AssertionError), \
                    patch("research.two_six.valve_pipe.two_six_valve_pipe.listen", side_effect=AssertionError), \
                    patch("research.two_six.valve_scout.two_six_valve_scout.listen", side_effect=AssertionError):
                track, u = boot(row, 22)
                self.assertEqual(track.prepared, ready)
                self.assertLess(track.prepared, track.now)
                self.assertEqual((track.sites, track.now), (baseline.sites, baseline.now))
                self.assertEqual(u._replace(port=u.port._replace(phase=old.port.phase)), old)
                port, (values, alarm) = header(track, u)
            self.assertEqual((values, alarm), ((1, 0), bit))
            other, result = header(baseline, old)
            self.assertEqual(result, (values, alarm))
            self.assertEqual(port._replace(phase=other.phase), other)
            self.assertEqual((track.now, track.probes), (baseline.now, baseline.probes))

    def test_reject_invalid(self):
        row = compile_row((("incX", 0),), State(0, 0, 0))
        with self.assertRaises(ValueError):
            skew(-1)
        with self.assertRaises(LimitError):
            boot(row, 12)
        with self.assertRaises(ValueError):
            listen(row, (), (), (), 0)
        with self.assertRaises(ValueError):
            matches([0, 0, 0], (0, 1, 2), (0, 0, 0), (), 3, (2, 0))
