from itertools import product
from unittest import TestCase
from unittest.mock import patch

from research.two_ray.overview.two_ray import State
from research.two_six.log.two_six_log import LimitError, Stream
from research.two_six.valve.two_six_valve import Reply, install
from research.two_six.valve_echo.two_six_valve_echo import Flags, forward, sense
from research.two_six.valve_relay.two_six_valve_relay import compact, contact


class SixValveEchoTest(TestCase):
    def test_every_neighborhood_and_digit(self):
        for a, b, d, e in product((0, 1), repeat=4):
            samples = []
            for i in range(6):
                c = i & 1
                x = a << 5 | b << 4 | c << 3 | d << 2 | e << 1 | 1
                q = sense(Reply(x, 6), 3, (i >> 1) & 1, i >> 2)
                self.assertEqual(q.delay, 1+d)
                self.assertEqual(q.flags, Flags(i % 2 != 0, i % 3 != 0))
                self.assertEqual(q.raw, c ^ q.mask)
                samples.append(q)
            self.assertEqual(len({(v.mask, v.delay) for v in samples}), 1)
            self.assertNotEqual(samples[0].raw, samples[1].raw)

    def test_full_header_no_new_branch_seek(self):
        row, t = install((("incX", 0),), State(0, 0, 0))
        p = contact(Stream(row), t)
        with patch("research.two_six.valve.two_six_valve.seek", side_effect=AssertionError), \
                patch("research.two_six.valve_relay.two_six_valve_relay.seek", side_effect=AssertionError):
            a, b = (forward(p.input(e), p.distance, p.context, show=True) for e in (0, 1))
        self.assertEqual(p.time+14-p.distance, 289139)
        self.assertEqual(a.sample, (1, 0, 0, (0, 1)))
        self.assertEqual(b.sample, (1, 0, 1, (1, 0)))
        self.assertEqual((p.time+a.display.time, p.time+b.display.time), (4155785, 4024713))

    def test_compact_common_time_and_opposite_branch(self):
        row, t = compact(0, 0)
        p = contact(Stream(row), t, short=True)
        with patch("research.two_six.valve.two_six_valve.seek", side_effect=AssertionError), \
                patch("research.two_six.valve_relay.two_six_valve_relay.seek", side_effect=AssertionError), \
                patch("research.two_six.valve_relay.two_six_valve_relay.read", side_effect=AssertionError):
            a, b = (forward(p.input(e), p.distance, p.context, short=True) for e in (0, 1))
        self.assertEqual(p.time+14-p.distance, 758163)
        self.assertEqual((p.time+a.sample.delay, p.time+b.sample.delay), (758185, 758185))
        self.assertEqual((a.sample.raw, b.sample.raw), (0, 1))
        self.assertEqual((a.choice, b.choice), ((0, "half"), (2, "stay")))
        self.assertEqual((p.time+a.checkpoint, p.time+b.checkpoint), (6132136, 8229288))

    def test_truncated_neighbors(self):
        with self.assertRaises(LimitError):
            sense(Reply(1, 4), 3, 0, 0)
