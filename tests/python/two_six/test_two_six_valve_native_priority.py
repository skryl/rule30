from unittest import TestCase
from unittest.mock import patch

from research.two_ray.overview.two_ray import State
from research.two_six.log.two_six_log import LimitError
from research.two_six.valve_loader.two_six_valve_loader import compile_row
from research.two_six.valve_native.two_six_valve_native import PROGRAM, boot
from research.two_six.valve_native_priority.two_six_valve_native_priority import Flags, header, observe, sweep


class SixValveNativePriorityTest(TestCase):
    def test_all_routes(self):
        for x, y in [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0)]:
            row = compile_row(PROGRAM, State(0, x, y))
            _, unit = boot(row, 22)
            with patch("research.two_six.valve_learn.two_six_valve_learn.command", side_effect=AssertionError):
                z = unit.port.row
                flags = observe(z)
                self.assertEqual(flags, Flags(y > 0, x+y == 0, x > 0 and y == 0))
                self.assertEqual(sum(flags), 1)
                self.assertEqual(flags.mode, "third" if y else "half" if x else "stay")
                self.assertEqual(observe(z, 0), Flags(0, x == 0, x > 0))
                self.assertEqual(observe(z, 1), Flags(1, 0, 0))

    def test_joint_alarm_written(self):
        src = compile_row(PROGRAM, State(0, 0, 0))
        reader, unit = boot(src, 22)
        before = len(reader.jobs)
        flags = observe(unit.port.row)
        port, ((a, b), bit) = header(reader, unit, flags)
        self.assertEqual((a, b, bit), (1, 0, 1))
        self.assertEqual(len(reader.jobs), before+3)
        self.assertGreater(reader.jobs[before].launch, unit.port.now+97)
        self.assertEqual(port.width, unit.port.width+9)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            _ = Flags(0, 0, 0).mode
        with self.assertRaises(ValueError):
            _ = Flags(1, 0, 1).mode
        src = compile_row(PROGRAM, State(0, 0, 0))
        reader, unit = boot(src, 22)
        with self.assertRaises(ValueError):
            observe(unit.port.row, 7)
        with self.assertRaises(LimitError):
            sweep(reader, unit)
