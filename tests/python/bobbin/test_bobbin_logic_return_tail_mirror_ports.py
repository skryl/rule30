"""Replay the two histories and inspect the actual binary sweep endpoints."""
from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_ports import (
    INWARD, OUTWARD, Ports, replay,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_select import State, digits, run
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


class PortsTests(unittest.TestCase):
    def test_preserving_lane(self):
        for b, slot, lane in [(0, '2323', '2114'), (1, '0114', '3024')]:
            def view(v):
                return tuple((i+b) % 5 for i in digits(v))
            self.assertEqual(drive(digits(slot), view(OUTWARD)), (digits(lane), ()))
            self.assertEqual(drive(digits(lane), view(INWARD)), (digits(slot), ()))
            path = digits('0000'+str(b)+lane)
            self.assertEqual(drive(path, (0,)), (path, (0,)))

    def test_independent_words(self):
        gaps = [('31', '440'), ('001', '21'), ('', '4'), ('2010', '103')]
        for b, counts in product((0, 1), [(0, 0, 0, 0), (2, 7, 16, 3), (0, 1, 380, 0)]):
            out = run(*Ports().install_words(counts, b, gaps, (1, 4)), 9)
            t = '1'*counts[0]+gaps[0][b]
            for n, g in zip(counts[1:], gaps[1:]):
                t += '0'*n+g[b]
            self.assertEqual(out.state, State((1, 4)[b], digits(t)))

    def test_single_choice(self):
        for b, counts in product((0, 1), [(0, 13), (13, 0), (27, 1)]):
            out = replay(counts, b, '10', '01')
            self.assertEqual(out.state, State(0, (0,)*counts[b]))

    def test_total(self):
        for b in (0, 1):
            out = replay((0, 3, 7), b, '100', '011')
            self.assertEqual(out.bits, 551951770)
            self.assertEqual(out.state, State(0, (0,)*(10*b)))
        for b in (0, 1):
            out = replay((5,), b, '0', '1')
            self.assertEqual(out.state, State(0, (0,)*(5*b)))

    def test_invalid(self):
        for args in [([], 0, '', ''), ([1], 1, '00', '1'), ([1, -1], 0, '01', '10'),
                     ([0], 2, '0', '1'), ([2], 1, 'a', '1')]:
            with self.assertRaises(ValueError):
                replay(*args)
