from itertools import product
from unittest import TestCase
from unittest.mock import patch

from research.two_ray.overview.two_ray import State
from research.two_six.overview.two_six import select
from research.two_six.log.two_six_log import LimitError, Stream
from research.two_six.valve.two_six_valve import Reply, Resume, install, snapshot
from research.two_six.valve_cursor.two_six_valve_cursor import alternatives, issue, load
from research.two_six.valve_relay.two_six_valve_relay import compact


class SixValveCursorTest(TestCase):
    def test_every_control_option(self):
        for op in (("incX", 0), ("incY", 1), ("decX", 1, 0), ("decY", 0, 1), ("halt",)):
            p = (op, ("halt",))
            for d, mask in product(range(6), (0, 1)):
                choices = alternatives(p, 0, mask, (d >> 1) & 1, d >> 2)
                for e in (0, 1):
                    raw = (d & 1) ^ mask ^ e
                    self.assertEqual(choices[raw], select(p, 0, d ^ e))

    def test_full_header(self):
        row, t = install((("incX", 0),), State(0, 0, 0))
        s = Stream(row)
        c = load(s, t)
        with patch.object(Stream, "header", side_effect=AssertionError), \
                patch.object(Stream, "payload", side_effect=AssertionError), \
                patch("research.two_six.valve_cursor.two_six_valve_cursor.read", side_effect=AssertionError):
            ticket, port = issue(c)
            a = ticket.resume(port)
            self.assertEqual(a.mark().time, 4155785)
        self.assertEqual((a.count, a.width, a.command), (5, 2, (0, "twice")))
        self.assertEqual(a.time, s.dispatch(t))
        self.assertEqual(a.board, snapshot(s, a.time))

    def test_single_stationary_command_selector(self):
        row, t = compact(0, 0)
        s = Stream(row)
        c = load(s, t, short=True)
        with patch.object(Stream, "header", side_effect=AssertionError), \
                patch.object(Stream, "payload", side_effect=AssertionError), \
                patch("research.two_six.valve_cursor.two_six_valve_cursor.read", side_effect=AssertionError), \
                patch("research.two_six.valve.two_six_valve.seek", side_effect=AssertionError):
            ticket, port = issue(c)
            self.assertEqual(ticket.choices, ((0, "half"), (2, "stay")))
            self.assertEqual((ticket.time, ticket.distance, ticket.delay), (758184, 35, 1))
            flipped = Reply(port.value ^ (1 << ticket.distance), port.length)
            a = ticket.resume(port)
            b = ticket.resume(flipped)
            self.assertEqual((a.command, b.command), ticket.choices)
        self.assertEqual((a.time, b.time), (6132136, 8229288))
        for i, v in enumerate((a, b)):
            self.assertEqual((v.count, v.width, v.address), (6, 2, 20))
            f = Resume(v.board)
            self.assertEqual(f.payload(0, v.offset), (6, 1, 6, 6, 2+i, 0))

    def test_limit(self):
        row, t = compact(0, 0)
        c = load(Stream(row), t, short=True)
        with self.assertRaises(LimitError):
            issue(c, 22)
