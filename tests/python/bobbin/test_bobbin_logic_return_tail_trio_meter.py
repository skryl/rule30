"""Check the phase-four writer, consuming read and two continuing binary clocks."""
import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_trio import PULSES
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_meter import (
    BEFORE, BEHIND, INLET, OUTLET, replay,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


def run(path, word):
    end, result = drive(tuple(map(int, path)), tuple(map(int, word)))
    return ''.join(map(str, end)), ''.join(map(str, result))


class MeterTest(unittest.TestCase):
    def test_write(self):
        for m in (0, 1, 4, 12):
            for t in (0, 1, 12, 23):
                h = '4'*(3*t)
                self.assertEqual(run(h, '1'*m+'2'), (h, '1'*(m+t)+'2'))

    def test_ports(self):
        for b in range(2):
            self.assertEqual(run(PULSES[1-b], BEFORE), (INLET[b], ''))
            self.assertEqual(run(OUTLET[b], BEHIND), (PULSES[1-b], ''))
            h = '10'+INLET[b]+'0'
            g = '1'+OUTLET[b]+('20' if b else '00')
            self.assertEqual(run(h, '11111'), (h, ''))
            for j in (0, 1, 3, 17):
                self.assertEqual(run(h, '1'*(5*j+1-b)+'2'), (g, ''))

    def test_replay(self):
        for m, size, commands, marks in (
            (3, 1192390605, 97708975840, 1847),
            (4, 1192390610, 97716228254, 169),
        ):
            a = replay(0, 13, m, 3)
            self.assertEqual((a.bits, a.commands, a.final_highs), (size, commands, marks))

    def test_feed(self):
        for n in (3, 4):
            h = ('111' if n == 3 else '444')+'4'*9
            self.assertEqual(run(h, '2'), (h, '1'*n+'2'))
            self.assertEqual(run(h+'4'*36, '2'), (h+'4'*36, '1'*(n+12)+'2'))

    def test_blank(self):
        for t, marks in ((3, 1847), (4, 169)):
            self.assertEqual(replay(t, 13, 0, 3).final_highs, marks)
        with self.assertRaises(ValueError):
            replay(0, 13, 0, 3)
