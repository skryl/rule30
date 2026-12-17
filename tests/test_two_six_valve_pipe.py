from unittest import TestCase
from unittest.mock import patch

from research.two_ray.overview.two_ray import State, advance
from research.two_ray.overview.two_ray_columns import Orbit
from research.two_six.log.two_six_log import LimitError, bits
from research.two_six.valve.two_six_valve import Reply
from research.two_six.valve_pipe.two_six_valve_pipe import (Trace, boot, columns, dispatch, header,
                                listen, matches, snapshot, tick)


class SixValvePipeTest(TestCase):
    def test_batch_matches_scalar_rule(self):
        row = Reply(0x13291, 40)
        cols = columns(row, 256)
        mask = (1 << row.length)-1
        for t in range(256):
            self.assertEqual(snapshot(cols, t), row)
            row = Reply(advance(row.value, 1, mask), row.length)

    def test_travelling_gate(self):
        row = Reply(1, 40)
        taps = tuple(Orbit().distance(j) for j in range(14))
        n = 1024
        cols = columns(row, n+8)
        for i in range(1, 9):
            phase = Trace(cols, taps, 0).prime(0, i)
            raw = [tuple((cols[d] >> t) & 1 for d in taps) for t in range(n+i)]
            for d in range(7):
                batch = matches(cols, taps, phase, bits((d, 7)), n)
                line = (0,)*i
                for t in range(n+i-1):
                    line = tick(phase, line, raw[t], d)
                    j = t+1-i
                    self.assertEqual(line[-1], (batch >> j) & 1 if j >= 0 else 0)
                    if line[-1]:
                        self.assertEqual(j % (1 << i), 0)

    def test_replay_block_boundaries(self):
        row = Reply(1, 40)
        taps = tuple(Orbit().distance(j) for j in range(12))
        phase = Trace(columns(row, 8), taps, 0).prime(0, 6)
        offset = None
        for chunk in (1, 11, 64, 257, 2048):
            k, tr = listen(row, taps, phase, bits((4, 7)), chunk=chunk)
            if offset is None:
                offset = k
            self.assertEqual(k, offset)
            self.assertEqual(tr.letter(6), 4)
            self.assertEqual(tr.letter(9), 7)
            self.assertEqual(tr.prime(0, 6), phase)

    def test_live_control(self):
        for op, anchor, arrival, output in [
                (("incX", 0), 5513, 2468233, 0), (("halt",), 7723, 1741355, 1)]:
            with patch.object(Orbit, "phase", side_effect=AssertionError), \
                    patch.object(Orbit, "digit", side_effect=AssertionError):
                u = boot((op,), State(0, 0, 0), 22)
                self.assertEqual((u.port.accepted, u.port.now), (anchor, anchor+10))
                with patch.object(Orbit, "distance", side_effect=AssertionError):
                    port, (inputs, alarm) = header(u)
            self.assertEqual((port.accepted, port.now), (arrival, arrival+19))
            self.assertEqual((inputs, alarm), ((1, 0), output))
            self.assertEqual(port.phase[:10], u.port.phase)
            mask = (1 << u.port.row.length)-1
            self.assertEqual(port.row.value, advance(u.port.row.value, port.now-u.port.now, mask))
            with self.assertRaises(LimitError):
                dispatch(u)

    def test_empty_and_invalid(self):
        with self.assertRaises(ValueError):
            tick((1,), (), (1,)*7, 0)
        with self.assertRaises(ValueError):
            tick((1,), (0,), (1,)*7, 7)
        with self.assertRaises(ValueError):
            columns(Reply(1, 2), 0)
        with self.assertRaises(LimitError):
            boot((("incX", 0),), State(0, 0, 0), 12)
