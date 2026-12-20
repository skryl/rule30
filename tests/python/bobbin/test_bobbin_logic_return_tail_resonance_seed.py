from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_tail_resonance_seed import (
    PULSE, ROUTE, TRACK, digits, replay, slots,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


class SeedTest(TestCase):
    def test_two_runs(self):
        off = replay(('021', '340'), '111110')
        on = replay(('021', '340'), '111111')
        self.assertEqual(off, (276348450, 0, 48, 4425692993, State(3, digits('0212'))))
        self.assertEqual(on, (276348450, 1, 47, 4491622243, State(2, digits('34022'))))
        self.assertEqual(slots('111110')[:-1], slots('111111')[:-1])

    def test_population(self):
        for pins in ('', '000', '0100', '110010101', '11'*5, '10001'+'1'*99):
            n, b = divmod(pins.count('1'), 5)
            out = replay(('', ''), pins)
            self.assertEqual(out.selector, b)
            self.assertEqual(out.state, State(3-b, (2,)*(n+b)))

    def test_origin(self):
        self.assertEqual(drive(digits(PULSE), (4,)), (digits(PULSE), digits('223000')))
        for i, path in enumerate(('42434411', '03444414021')):
            _, remnant = drive(digits(path), digits('30130'))
            self.assertEqual(remnant, digits(('3', '131')[i]))
            self.assertEqual(drive(digits(TRACK[i]), remnant), (digits(ROUTE[i]), (2,)*i))

    def test_invalid(self):
        for pins in ('11', '111', '1111', '1002'):
            with self.assertRaises(ValueError):
                replay(('', ''), pins)
