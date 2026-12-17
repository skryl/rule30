from unittest import TestCase

from research.two_ray.overview.two_ray import State
from research.two_ray.overview.two_ray_columns import Orbit
from research.two_six.valve_alu.two_six_valve_alu import after
from research.two_six.valve_loader.two_six_valve_loader import compile_row, receive
from research.two_six.valve_native.two_six_valve_native import PROGRAM, boot
from research.two_six.valve_native_next.two_six_valve_native_next import depth, observe
from research.two_six.valve_native_priority.two_six_valve_native_priority import observe as priority


class SixValveNativeNextTest(TestCase):
    def check_signals(self, z, x, y):
        u = observe(z)
        self.assertEqual((u.first, u.second), (y > 0, y > 1))
        self.assertEqual(priority(z).dec_y, u.first)
        self.assertEqual(priority(z).dec_x, x > 0 and y == 0)
        for b in (0, 1):
            edited = observe(z, b)
            self.assertEqual(edited.first, b)
            self.assertEqual(edited.second, b and y > 1)
            self.assertEqual(edited.second, (edited.left, edited.right) == (0, 1))

    def test_sixteen_phases(self):
        cases = {}
        for x in range(8):
            for y in range(4):
                r = compile_row(PROGRAM, State(0, x, y))
                key = receive(r).key
                orbit = Orbit(r.value)
                t = orbit.phase(key[:13])
                self.assertEqual(orbit.rays[:13], [1, 3, 4, 6, 7, 9, 15, 16, 21, 22, 25, 27, 28])
                z = after(r, t)
                mask = (1 << 30)-1
                triple = t, r.value & mask, z.value & mask
                self.assertEqual(cases.setdefault((2**x * 3**y) % 36, triple), triple)
                self.assertEqual(after(z, 8192).value & mask, z.value & mask)
                self.check_signals(z, x, y)
        self.assertEqual(len(cases), 16)

    def test_unmodified_loader(self):
        for x, y in [(0, 0), (1, 0), (1, 1), (0, 1), (0, 2), (2, 0)]:
            r = compile_row(PROGRAM, State(0, x, y))
            _, unit = boot(r, 22)
            self.check_signals(unit.port.row, x, y)
            self.assertEqual(observe(unit.port.row).modes[0], unit.command[1])

    def test_unit_speed(self):
        for t in (0, 10, 27, 1000):
            xs = [j+14-depth(t, j) for j in range(t+200)]
            self.assertEqual(xs[0], 14)
            self.assertTrue(all(abs(a-b) <= 1 for a, b in zip(xs, xs[1:])))
            self.assertEqual([xs[t+k]-t for k in (27, 51, 97, 153, 193)], [19, 42, 88, 141, 179])

    def test_invalid(self):
        src = compile_row(PROGRAM, State(0, 0, 0))
        with self.assertRaises(ValueError):
            observe(src, 2)
