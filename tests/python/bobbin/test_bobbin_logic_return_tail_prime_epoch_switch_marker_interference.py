"""Interference between equal-spaced marker packets and arbitrary raw strips."""

from itertools import product
from unittest import TestCase

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class InterferenceTest(TestCase):
    def test_parallel_gate(self):
        for d in (4, 8, 20, 64):
            for c, a, b in product(range(2), repeat=3):
                packet = f'{b}{a}{a ^ b}{b}{a}'
                gap = '0'*(2*d-5)
                word = packet+gap+'11011'+gap+f'110{c}'
                row = Row(word, 1-len(word), left='101', right='1101')
                _, out = sample(row, [(0, -4*d, 1), (d, -d-3, 4), (d, -3*d-3, 4)])
                self.assertEqual(out, [str(b), '1101', f'110{b ^ (1-a)}'])

    def test_raw_witness(self):
        for d in (1, 2, 4, 17, 83):
            for k in (0, 4, 7):
                control = ('01101'*(2*d+k))[:2*d+k]
                word = '0'*(2*d)+'1'+control
                row = Row(word, 1-len(word), left='1', right='1001')
                _, out = sample(row, [(0, -4*d-k, 1), (d, -3*d-k, 1)])
                self.assertEqual(out, ['0', '1'])
