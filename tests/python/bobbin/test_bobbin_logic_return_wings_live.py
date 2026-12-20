"""The live count survives a branch, including the self-generated cells."""
from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_wings_live as live
from research.bobbin.logic_return.bobbin_logic_return_fold import drive
from research.bobbin.logic_return.bobbin_logic_return_wings import left, right


class TestWingsLive(TestCase):
    def test_packets(self):
        for b in range(2):
            self.assertEqual(drive(live.ENTER[b], live.ALIGN), (live.PULSE[b], ''))
            for a, d in product(range(2), range(5)):
                self.assertEqual(drive(live.PULSE[b], live.PACKETS[a][d]),
                                 (live.PULSE[b], str(d) if a == b else ''))

    def test_fields(self):
        for b, x, q in product(range(2), (0, 2, 8, 50), (0, 7)):
            y = live.LOW[b]+5*q
            self.assertEqual(
                drive('10'+live.PULSE[b]+live.CLEAR[b], right(x)+left(y)),
                ('1'+live.ENTER[b]+live.FINISH[b], '2'*(x+live.GAIN[b])))

    def test_full_orbit(self):
        a, b = live.run(1, 1, 2), live.run(1, 0, 0)
        self.assertEqual(a[:7], ((7, 5), 0, 11, 23, 23, '31', 89))
        self.assertEqual(b[:7], ((6, 3), 1, 8, 24, 24, '4230', 105))
        self.assertEqual((a.commands, b.commands), (7690124275, 7792813505))

    def test_large_counts(self):
        r = live.run(1, 5**21, 5**25)
        self.assertEqual(r.final, 3*(5**21+8))

    def test_bad_address(self):
        with self.assertRaises(ValueError):
            live.run(0, 1, 1)
        with self.assertRaises(ValueError):
            live.run(-1, 1, 1)
