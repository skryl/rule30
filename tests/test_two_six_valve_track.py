from itertools import product
from unittest import TestCase
from unittest.mock import patch

from research.two_ray.overview.two_ray import State
from research.two_ray.overview.two_ray_columns import Orbit
from research.two_six.log.two_six_log import LimitError, bits
from research.two_six.valve_alu.two_six_valve_alu import after
from research.two_six.valve_loader.two_six_valve_loader import compile_row, receive
from research.two_six.valve_track.two_six_valve_track import Detector, FLIP, Track, boot, find, header, stream


class SixValveTrackTest(TestCase):
    def test_all_short_antiperiods(self):
        for size in (1, 2, 4, 8):
            for values in product(b"01", repeat=size):
                ref = bytes(values)
                cycle = ref+ref.translate(FLIP)
                windows = {(cycle+cycle)[k:k+size] for k in range(2*size)}
                self.assertEqual(len(windows), 2*size)
                line = Detector(ref)
                self.assertEqual([t for t, bit in enumerate(cycle*3) if line.tick(bit-48)],
                                 [2*size, 4*size])

    def test_streaming_and_search(self):
        row = compile_row((("incX", 0),), State(0, 0, 0))
        track = Track(row, 10)
        for i in range(10):
            track.discover()
            site = track.sites[-1]
            self.assertEqual(len(track.needle), 1 << i)
            self.assertEqual(after(row, track.now), track.row)
            self.assertEqual(track.catchup, site)
            old = after(row, track.now-len(track.needle))
            _, (word,), _ = stream(old, (site,), len(track.needle))
            self.assertEqual(word, track.needle)
            physical = track.row
            result, t, tape = find(physical, site, word, word, True, site+1)
            self.assertEqual(t, 2*len(word))
            detector = Detector(word.translate(FLIP))
            for bit in word:
                detector.tick(bit-48)
            for j in range(t):
                self.assertEqual(detector.tick(physical.read(site)), j == 0)
                self.assertEqual(physical.read(site+1), tape[j]-48)
                physical = after(physical, 1)
            self.assertTrue(detector.tick(physical.read(site)))
            self.assertEqual(physical, result)

    def test_full_key_and_first_success(self):
        row = compile_row((("incX", 0),), State(0, 0, 0))
        data = receive(row)
        track, u = boot(row, 22)
        p = u.port
        self.assertEqual(tuple(p.row.read(j) for j in p.taps), data.key)
        self.assertEqual(p.now, 22665)
        self.assertEqual(len(p.ref), 512)
        track.dest = track.dest[0], p.width+3
        v, _ = track.write(p, 6)
        job = track.jobs[-1]
        # Independently compare all protected taps at every trial tick.
        physical = after(row, job.launch)
        target = data.key[:-3]+bits((6, 7))
        for t in range(job.launch, v.now+1):
            raw = tuple(physical.read(j) for j in v.taps)
            self.assertEqual(raw == target, t == v.now)
            physical = after(physical, 1)
        self.assertLess(v.now-job.launch, 1 << (p.width+6))
        self.assertEqual(len(v.ref), 8*len(p.ref))

    def test_controller_and_routes(self):
        for op, boot_at, accepted, flag in [(("incX", 0), 22665, 26289289, 0),
                                            (("halt",), 32043, 12005675, 1)]:
            row = compile_row((op,), State(0, 0, 0))
            with patch.object(Orbit, "column", side_effect=AssertionError), \
                    patch("research.two_six.valve_loader.two_six_valve_loader.initial", side_effect=AssertionError), \
                    patch("research.two_six.valve_pipe.two_six_valve_pipe.listen", side_effect=AssertionError), \
                    patch("research.two_six.valve_scout.two_six_valve_scout.listen", side_effect=AssertionError):
                track, u = boot(row, 22)
                port, (values, alarm) = header(track, u)
            self.assertEqual((u.port.now, port.now), (boot_at, accepted))
            self.assertEqual((values, alarm), ((1, 0), flag))
            self.assertEqual(len(port.ref), 262144)
            self.assertEqual(track.catchup, track.sites[-1])
            old = (0,)*14
            end = 0
            for job in track.jobs:
                self.assertLessEqual(end, job.release)
                self.assertEqual(len(job.positions), 14)
                self.assertLessEqual(job.launch, job.accepted)
                for prev, site in zip(old, job.positions):
                    self.assertLessEqual(prev, site)
                    self.assertLessEqual(site-prev, job.launch-job.release)
                old = job.positions
                end = job.finish
            self.assertEqual(old[-1], track.sites[u.port.width+3])
            self.assertEqual(port.row.read(old[-1]), alarm)

    def test_reject_invalid(self):
        row = compile_row((("incX", 0),), State(0, 0, 0))
        with self.assertRaises(LimitError):
            boot(row, 12)
        with self.assertRaises(ValueError):
            find(row, 1, b"101", b"11", False)
        with self.assertRaises(ValueError):
            stream(row, (), -1)
