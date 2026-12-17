from itertools import product
from random import Random
import unittest

from research.motor.loop import motor_loop
from research.motor.route import motor_route as route
from research.quick_library.steer_signal.quick_library_steer_signal import replay as watch

ROWS = tuple(product((0, 1), repeat=4))


class StoredRoute(unittest.TestCase):
    def test_literal(self):
        for row in ROWS:
            launch = route.payload(*row)
            for k, site in enumerate((170, 172, 192, 221)):
                other = list(row)
                other[k] ^= 1
                self.assertEqual(route.payload(*other) ^ launch, 1 << (site-111))
            self.assertEqual(route.payload(*row, 31) ^ launch, 31 << 420)
        with self.assertRaises(ValueError):
            route.payload(0, 2, 0, 0)
        with self.assertRaises(ValueError):
            route.payload(0, 0, 1, 1, -1)

    def test_control_and_alarm(self):
        for a, b, x, y in ROWS:
            row = route.replay(a, b, x, y)
            self.assertEqual(row.stored, 1-(a & b))
            self.assertEqual(row.address, a & b)
            self.assertEqual(row.resets, 10 if a & b else 8)
            self.assertEqual(row.decision_tick, 396 if a & b else 352)
            self.assertEqual(row.decision_bit, y if a & b else x)
            if row.decision_bit:
                self.assertEqual(row.signal_tick, 666 if a & b else 596)
            else:
                self.assertIsNone(row.signal_tick)

    def test_arbitrary_suffixes(self):
        rng = Random(88)
        for a, b, x, y in ROWS:
            suffix = 1 | rng.getrandbits(538)
            result = route.replay(a, b, x, y, suffix)
            _, decision, alarm = watch(
                motor_loop.load(route.payload(a, b, x, y, suffix)), 830)
            self.assertEqual(result.signal_tick, alarm)
            self.assertEqual(decision, result.decision_tick if result.decision_bit else None)
            self.assertEqual(result.decision_bit, y if a & b else x)

    def test_exterior_inverse(self):
        for a, b, x, y in ROWS:
            original = route.payload(a, b, x, y, 0x87B1)
            tape = original
            n = 8+2*(a & b)
            for _ in range(n):
                self.assertTrue(motor_loop.enabled(tape))
                tape = motor_loop.payload(tape)
            self.assertFalse(motor_loop.enabled(tape))
            self.assertEqual(tape.bit_length(), original.bit_length()+20*n)
            for _ in range(n):
                tape = motor_loop.previous(tape)
            self.assertEqual(tape, original)

    def test_two_independent_diagnostics(self):
        for suffix in (0, 1, (1 << 302)-1):
            for a, b, x, y in ROWS:
                changed = route.replay(a, b, x, y, suffix, edit=(88, 150))
                self.assertEqual(changed.address, 1-(a & b))
                self.assertEqual(changed.resets, 8 if a & b else 10)
                self.assertEqual(changed.decision_bit, 0)
                self.assertIsNone(changed.signal_tick)
                self.assertEqual(route.address_edit(a, b, x, y, suffix), not (a & b))

    def test_python_reference(self):
        for row in ((0, 1, 1, 0), (1, 1, 0, 1), (1, 0, 0, 1)):
            ref = route.replay(*row, backend="python")
            self.assertEqual(route.replay(*row).signal_tick, ref.signal_tick)
