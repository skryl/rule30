from unittest import TestCase
from unittest.mock import patch

from research.two_ray.overview.two_ray import State
from research.two_six.log.two_six_log import LimitError
from research.two_six.valve_alu.two_six_valve_alu import after
from research.two_six.valve_learn.two_six_valve_learn import boot as learned_boot
from research.two_six.valve_loader.two_six_valve_loader import compile_row
from research.two_six.valve_native.two_six_valve_native import PROGRAM, Trace, amend, boot, observe, probe


class SixValveNativeTest(TestCase):
    def test_all_leading_digits(self):
        for x, y, residue in [(0, 0, 973), (0, 1, 717), (1, 0, 77),
                               (1, 1, 333), (2, 0, 845), (0, 2, 717)]:
            src = compile_row(PROGRAM, State(0, x, y))
            track, expected = learned_boot(src, 22)
            with patch("research.two_six.valve_learn.two_six_valve_learn.command", side_effect=AssertionError), \
                    patch("research.two_six.valve_track.two_six_valve_track.command", side_effect=AssertionError):
                reader, u = boot(src, 22)
            self.assertEqual(reader.jobs, track.jobs)
            self.assertEqual(u, expected)
            self.assertEqual(u.port.now % 1024, residue)
            self.assertEqual(reader.sites[:10], (1, 3, 4, 6, 7, 9, 15, 16, 21, 22))
            for k in (0, 1, 8):
                row = after(u.port.row, 1024*k)
                t = observe(row)
                self.assertEqual(t, Trace(x == 0, y == 0, y > 0, x+y == 0, x+y == 0))
                self.assertEqual(u.command, t.command)
                self.assertEqual(amend(row, t.active), after(row, 3))
                self.assertEqual(amend(row, 0).value ^ amend(row, 1).value, 1 << 22)
                self.assertEqual(probe(row, t.active), t.joint)
                self.assertEqual(probe(row, 0), x == 0)
                self.assertEqual(probe(row, 1), 0)

    def test_literal_25_bit_certificate(self):
        for d, date in enumerate((333, 973, 77, 717, 845)):
            src = compile_row(PROGRAM, State(0, 0 if d%2 else 1, 0))
            row = after(src, date)
            self.assertEqual(observe(row).active, d%3 == 0)
            self.assertEqual(observe(row).joint, d == 1)
            self.assertEqual(probe(row, 0), d%2)
            self.assertEqual(probe(row, 1), 0)

    def test_reject_unsupported(self):
        with self.assertRaises(ValueError):
            boot(compile_row((("halt",),), State(0, 0, 0)))
        src = compile_row(PROGRAM, State(0, 0, 0))
        with self.assertRaises(LimitError):
            boot(src, 12)
        with self.assertRaises(ValueError):
            amend(src, 2)
