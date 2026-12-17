from unittest import TestCase

from research.two_ray.overview.two_ray import State
from research.two_six.log.two_six_log import LimitError, Stream, bits
from research.two_six.valve.two_six_valve import Resume, install, snapshot
from research.two_six.valve_alu.two_six_valve_alu import after
from research.two_six.valve_relay.two_six_valve_relay import compact, contact, run, table


class SixValveRelayTest(TestCase):
    def check_contact(self, s, port):
        self.assertEqual(snapshot(s, port.time), port.board)
        a = port.context.address
        self.assertEqual(port.input(True).value ^ port.input(False).value,
                         1 << port.distance)
        old = Resume(port.board)
        for edit in (False, True):
            r = port.input(edit)
            now = Resume(r)
            self.assertEqual(now.orbit.distance(a), old.orbit.distance(a))
            self.assertEqual(now.orbit.word(0, a), old.orbit.word(0, a))
            self.assertEqual(now.orbit.digit(0, a), old.orbit.digit(0, a) ^ edit)
            t = port.context.close(r, 24)
            closed = Resume(after(r, t))
            self.assertEqual(closed.orbit.word(0, a+6),
                             old.orbit.word(0, a)+bits((2+edit, 7)))
            if not edit:
                self.assertEqual(t, 0)

    def test_full_header_feedback(self):
        p = (("incX", 0),)
        row, t = install(p, State(0, 0, 0))
        s = Stream(row)
        port = contact(s, t)
        self.assertEqual((port.time, port.context.address, port.distance),
                         (289161, 13, 36))
        self.check_contact(s, port)
        self.assertEqual(port.context.close(port.input(True), 24), 393216)
        a, b = (run(port, e, display=True) for e in (False, True))
        self.assertEqual(a.checkpoint, s.dispatch(t))
        self.assertEqual(a[:5], (3631497, p, (0, (2, 0)), 3631596, 0))
        self.assertEqual(b[:5], (3500425, p, (0, (3, 0)), 3500620, 1))
        self.assertEqual((a.display.time, b.display.time), (4155785, 4024713))
        for v in (a, b):
            # Both gate traces coincide at equal absolute ticks.
            self.assertEqual(s.orbit.bit(v.sample, 16), v.zero)

    def test_compact_three_label_loop(self):
        row, t = compact(0, 0)
        s = Stream(row)
        port = contact(s, t, short=True)
        self.assertEqual((t, port.time, port.context.address, port.distance),
                         (1192, 758184, 14, 35))
        self.check_contact(s, port)
        self.assertEqual(port.context.close(port.input(True), 24), 0)
        a, b = (run(port, e, short=True) for e in (False, True))
        self.assertEqual(a[:5], (6132136, table(0, 0), (1, (2, 0)), 6132460, 0))
        self.assertEqual(b[:5], (8229288, table(0, 0), (1, (3, 0)), 8229452, 1))

    def test_limits(self):
        with self.assertRaises(ValueError):
            compact(1, 2)
        with self.assertRaises(LimitError):
            compact(0, 0, 9)
        row, t = compact(0, 0)
        with self.assertRaises(LimitError):
            contact(Stream(row), t, short=True, cells=17)
