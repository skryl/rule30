"""Exact checks of the seven-sweep ternary selector and arithmetic call."""
import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_trio import (
    DIGITS, ENTER, EXAMPLE, GROW, LAND, LAUNCH, LEAVE, POST, PRE, PULSES,
    SINGLE, SINK, SOURCE, TARGETS, UNIT, deploy, replay, suffixes,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


def send(path, word):
    return tuple(''.join(map(str, s)) for s in drive(tuple(map(int, path)), tuple(map(int, word))))


class Trio(unittest.TestCase):
    def test_selector(self):
        for k, packets in enumerate(SINGLE):
            for d, packet in enumerate(packets):
                w = deploy(packet)
                for i, p in enumerate(PULSES):
                    self.assertEqual(send(p, w), (p, str(d) if i == k else ''))

    def test_adapters(self):
        self.assertEqual(send(GROW, '2'), (GROW, UNIT))
        for i, p in enumerate(PULSES):
            self.assertEqual(send(LEAVE[i], LAUNCH+deploy(PRE)), (p+SOURCE[i], ''))
            self.assertEqual(send(p+SINK[i], deploy(POST)+LAND), (ENTER[i][1:], ''))

    def test_population(self):
        for i, s in enumerate(suffixes(EXAMPLE)):
            a = ENTER[i]+s
            self.assertEqual(len(a), 139)
            for x in range(4):
                y = EXAMPLE[i].evaluate(x)-EXAMPLE[i].add
                self.assertEqual(send(a, UNIT*(5*x+DIGITS[i])), (LEAVE[i]+s, UNIT*y))

    def test_binary(self):
        for i, expected in enumerate([11, 17, 33]):
            result = replay(25+DIGITS[i])
            self.assertEqual((result.result, result.marker, result.sweeps), (expected, TARGETS[i], 139))

    def test_unsupported(self):
        for n in (0, 7, -1):
            with self.assertRaises(ValueError):
                replay(n)
