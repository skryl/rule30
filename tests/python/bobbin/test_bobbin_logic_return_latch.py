from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_latch import (
    Latch, ROUTE, UNIT, run,
)
from research.bobbin.logic_return.bobbin_logic_return_program import replay, units
from tests.python.bobbin.test_bobbin_logic_return_program import follow


class LatchTests(TestCase):
    def test_register(self):
        s, t = '0111113'+ROUTE, '1111113'+ROUTE
        self.assertEqual(follow(s, UNIT), (t, ''))
        self.assertEqual(follow(s, UNIT*5), (s, '0'))
        self.assertEqual(follow(s, UNIT*16), (t, '000'))

    def test_whole_continuation(self):
        for side in ('x', 'y'):
            machine = Latch()
            code = tuple(map(machine.text, ('134', '31', '41')))
            frame = machine.controller(side, code)
            for x, y in ((1, 1), (2, 3), (4, 2)):
                result = replay(*machine.load(frame, x, y), 47)
                expected = ('134'+'0'*units(x-(side == 'x'))+'31'+
                            '0'*units(y-(side == 'y'))+'41')
                self.assertEqual(result.cursor, 0)
                self.assertEqual(result.highs, tuple(map(int, expected)))

    def test_raw_program(self):
        for side, x, y, size, ticks in (
            ('x', 0, 3, 377238955, 754477910),
            ('y', 3, 0, 292396955, 584793910),
            ('x', 2, 3, 377239285, 1632505905),
            ('y', 3, 2, 292397285, 1408045770),
        ):
            result = run(side, x, y)
            self.assertEqual((result.length, result.commands), (size, ticks))
            self.assertEqual(result.state, 'returned' if min(x, y) == 0 else 'no highs')

    def test_invalid(self):
        with self.assertRaises(ValueError):
            run('z', 0, 0)
        with self.assertRaises(ValueError):
            run('x', 0, -1)
