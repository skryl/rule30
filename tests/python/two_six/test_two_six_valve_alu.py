from itertools import product
from unittest import TestCase
from unittest.mock import patch

from research.two_ray.overview.two_ray import State
from research.two_six.overview.two_six import gate, initial, step
from research.two_six.log.two_six_log import LimitError, Stream, bits, parse
from research.two_six.valve.two_six_valve import Reply, Resume, install, plan, snapshot
from research.two_six.valve_alu.two_six_valve_alu import after, capture, delays, route, sweep


class SixValveALUTest(TestCase):
    def test_all_digits_and_modes(self):
        seed = Reply(1 | (0x5135 << 17), 35)
        for i, (a, b, c) in enumerate(product(range(6), repeat=3)):
            r = after(seed, i)
            for mode in ("stay", "twice", "triple", "half", "third"):
                t, m, h = delays(r, route(mode, a, b, c))
                latch, reply = capture(r, 10, mode, a, b, c)
                self.assertTrue(max(m, h) < t <= 571)
                self.assertGreaterEqual(t, 77)
                self.assertEqual((t, after(r, m).output, after(r, h).output),
                                 (latch.elapsed, latch.mi, latch.hi))
                self.assertEqual(reply, after(r, t))
                d = gate(mode, a, b, c)
                self.assertEqual(latch.digit(reply), d)
                self.assertEqual(latch.digit(reply.flip()), d ^ 1)

    def test_instruction_sweep_without_arithmetic_or_old_row(self):
        c = State(0, 0, 0)
        for op in ("incX", "incY", "decX", "decY", "halt"):
            p = ((op, 0),) if op.startswith("inc") else (
                ((op, 0, 0),) if op.startswith("dec") else ((op,),))
            row, t = install(p, c)
            s = Stream(row)
            context = plan(s, t)
            u = t+context.elapsed
            r = snapshot(s, u)
            with patch.object(s.orbit, "bit", side_effect=AssertionError), \
                    patch.object(Resume, "run", side_effect=AssertionError), \
                    patch("research.two_six.valve.two_six_valve.gate", side_effect=AssertionError), \
                    patch("research.two_six.overview.two_six.gate", side_effect=AssertionError), \
                    patch("research.two_six.overview.two_six.select", side_effect=AssertionError):
                strokes = list(sweep(context, r))
            expected = step(p, initial(p, c))
            self.assertEqual(tuple(k.digit for k in strokes), expected[1])
            self.assertEqual(u+strokes[-1].time, s.dispatch(t))
            check = Resume(strokes[-1].board)
            self.assertEqual(parse(check.payload(0, 4), 1)[-1], expected)

    def test_only_last_response_changes(self):
        p = (("incX", 0),)
        row, t = install(p, State(0, 0, 0))
        s = Stream(row)
        c = plan(s, t)
        u = t+c.elapsed
        reports = []
        for stroke in sweep(c, snapshot(s, u)):
            latch = stroke.latch
            phase = u+stroke.time-stroke.duration
            self.assertEqual(snapshot(s, phase), stroke.reply)
            stamps = []
            for reply in (stroke.reply, stroke.reply.flip()):
                delay = latch.push(reply)
                digit = latch.digit(reply)
                q = Resume(after(reply, delay))
                self.assertEqual(q.orbit.word(0, latch.address+6)[latch.address:],
                                 bits((digit, 7)))
                stamps.extend((digit, phase+delay))
            reports.append((latch.address, phase, *stamps))
        self.assertEqual(reports, [(13, 35772, 2, 289161, 3, 240009),
                                   (16, 289500, 0, 3631497, 1, 485769)])

    def test_rejects_invalid_inputs_and_insufficient_strip(self):
        with self.assertRaises(ValueError):
            route("stay", 0, 6, 0)
        with self.assertRaises(ValueError):
            route("bad", 0, 0, 0)
        with self.assertRaises(ValueError):
            after(Reply(1, 17), -1)
        latch, reply = capture(Reply(1, 17), 10, "stay", 0, 1, 0)
        with self.assertRaises(LimitError):
            latch.push(reply)
