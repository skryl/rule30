from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_program import replay as at, units
from research.bobbin.logic_return.bobbin_logic_return_reusable import (
    Frame, HALT, MAKE, PATH, REPLY, TEST, UNIT, Reusable, replay, run,
)
from tests.python.bobbin.test_bobbin_logic_return_program import follow


class ReusableTests(TestCase):
    def test_recycle(self):
        self.assertEqual(follow(MAKE, '0'), (MAKE, UNIT))
        self.assertEqual(follow(TEST, UNIT), (REPLY, ''))
        for digit, route in PATH.items():
            self.assertEqual(follow(TEST+route, 5*UNIT), (TEST+route, digit))
            self.assertEqual(follow(TEST+route, 16*UNIT), (REPLY+route, digit*3))

    def test_release(self):
        machine = Reusable()
        banks = tuple(map(machine.text, ('134', '31', '41')))
        for side in 'xy':
            for u, v in ((UNIT, '2'), ('1', UNIT)):
                frame = machine.guard(side, Frame(banks, u, v))
                result = at(*machine.install_frame(frame, 2, 2), 58)
                target = '134'+u*units(2-(side == 'x'))+'31'+v*units(2-(side == 'y'))+'41'
                self.assertEqual(result.cursor, 0)
                self.assertEqual(result.highs, tuple(map(int, target)))

    def test_dormant(self):
        machine = Reusable()
        frame = machine.build(('x?', ('y?', HALT)))
        for x, y, expected in (
            (0, 0, (464908665, 929817330, 2, 'returned')),
            (1, 0, (464908740, 40447145515, 61, 'returned')),
            (1, 1, (464908745, 41990468440, 167, 'exhausted')),
        ):
            self.assertEqual(replay(*machine.install_frame(frame, x, y))[:4], expected)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            run(('x-', HALT), 2, 0)
        with self.assertRaises(ValueError):
            run(HALT, -1, 0)
