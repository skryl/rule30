from copy import deepcopy
from unittest import TestCase

from research.two_ray.overview.two_ray import State
from research.two_six.log.two_six_log import bits
from research.two_six.valve.two_six_valve import Reply
from research.two_six.valve_alu.two_six_valve_alu import after
from research.two_six.valve_dual.two_six_valve_dual import boot, command, compile_row, trace
from research.two_six.valve_dual_pulse.two_six_valve_dual_pulse import before, local, prepare
from research.two_six.valve_learn.two_six_valve_learn import Divider, wait


class SixValveDualPulseTest(TestCase):
    def test_local_prediction(self):
        for x in range(256):
            row = Reply(x, 8)
            out = after(row, 1)
            for j in range(2, 8):
                self.assertEqual(local(row, j), out.read(j))

    def test_divider_prediction(self):
        p = (("decY", 0, 0),)
        r = compile_row(p, State(0, 2, 1))
        for level in (0, 1, 6, 13, 14, 15):
            d = Divider(25, level, r.read(25))
            e = Divider(27, 9, r.read(27))
            actual, time, _ = wait(r, deepcopy(d), deepcopy(e))
            prior, t = before(r, d, e)
            self.assertEqual((after(prior, 1), t+1), (actual, time))
            self.assertEqual(d.state, d.mask)
            self.assertEqual(local(prior, d.site), d.anchor)

    def test_real_request(self):
        for op in ("decX", "decY"):
            p = ((op, 0, 0),)
            for x, y in ((0, 0), (1, 0), (0, 1)):
                reader, u = boot(compile_row(p, State(0, x, y)))
                if op == "decY" and not x and not y:
                    # Leave a full letter between the branch input and final clock.
                    port, _ = reader.write(u.port, 6)
                    u = u._replace(port=port)
                direct = deepcopy(reader)
                accepted, _ = direct.write(u.port, 5, lag=30)
                pulse = prepare(reader, u.port, 30, bits((5, 7)))
                self.assertEqual(pulse.launch, direct.jobs[-1].launch)
                self.assertEqual(pulse.now+1, accepted.now)
                i = u.offset+3*u.first
                j = i if op == "decX" else i+2
                original = pulse.send(j, False)
                edited = pulse.send(j, True)
                self.assertEqual(original, accepted)
                self.assertEqual(command(trace(original), p, 0, i), u.command)
                self.assertNotEqual(command(trace(edited), p, 0, i), u.command)
                for k in range(j):
                    self.assertEqual(trace(original).raw(k), trace(edited).raw(k))
                for port in (original, edited):
                    self.assertEqual(trace(port).letter(u.port.width), 5)
                    self.assertEqual(trace(port).letter(u.port.width+3), 7)

    def test_too_close(self):
        p = (("decX", 0, 0),)
        reader, u = boot(compile_row(p, State(0, 0, 0)))
        pulse = prepare(reader, u.port, 30, bits((5, 7)))
        with self.assertRaises(ValueError):
            pulse.send(u.port.width-1, True)
