"""Independent targets, two address families and exact raw continuation."""
from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_wings_choice as w
from research.bobbin.logic_return.bobbin_logic_return_fold import drive
from research.bobbin.logic_return.bobbin_logic_return_wings import left, right


class TestWingsChoice(TestCase):
    def test_packets(self):
        for a, b, d in product(range(2), range(2), range(5)):
            self.assertEqual(drive(w.SIGNAL[b], w.PACKETS[a][d]),
                             (w.SIGNAL[b], str(d) if a == b else ''))

    def test_drains(self):
        for b, (x, y) in enumerate(w.ADDRESSES):
            for u, v in product((0, 5, 145), repeat=2):
                phases = '13'+w.SIGNAL[b]+w.CLEAR[b]
                self.assertEqual(drive(phases, right(x+u)+left(y+v)),
                                 ('1'+w.SIGNAL[b]+w.REST[b], ''))

    def test_raw(self):
        self.assertEqual(w.run(0, 0, 0), ((3, 0), 0, 14013691, 77303025, 38, 0, ''))
        self.assertEqual(w.run(1, 0, 0), ((1, 3), 1, 9593996, 163629635, 44, 0, '10000'))
        self.assertEqual(w.run(1, 2, 2), ((3, 0), 0, 9594016, 163940560, 44, 0, ''))

    def test_same_program(self):
        machine = w.Choice()
        targets = ('1001101', '011101011')
        program = machine.program(1, *targets)
        for b, (x, y) in enumerate(((2, 2), (0, 0))):
            raw, node = machine.install(program, x+5**23, y+5**29)
            _, t, _, raw, node = w.execute(raw, node, 44)
            self.assertEqual((t % 5, raw.bits(node)), (len(targets[b]) % 5,
                                                      w.sweep(0, targets[b])[1]))

    def test_errors(self):
        with self.assertRaises(ValueError):
            w.run(0, 0, 1)
        with self.assertRaises(ValueError):
            w.run(0, -1, 0)
        with self.assertRaises(ValueError):
            w.run(0, 0, 0, true='bad')
