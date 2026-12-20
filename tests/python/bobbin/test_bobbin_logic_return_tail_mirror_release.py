"""Replay the actual five appendants, including the final sweep of lows."""
from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_release import (
    MARKERS, install, program, replay,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan
from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE


def sweeps(word, age, a, b, n):
    raw, node = install(word, age, a, b)
    elapsed = 0
    for _ in range(n):
        size = raw.length[node]
        raw, node = raw.sweep(node, elapsed % 5)
        elapsed += size
    return scan(elapsed, raw.bits(node))


class Release(unittest.TestCase):
    def test_uncompressed(self):
        for a, b in product(range(2), repeat=2):
            raw, node = install('020', 1, a, b)
            bits, elapsed = raw.bits(node), 0
            self.assertEqual(len(bits), 19+180*(a+b))
            for _ in range(3):
                bits, elapsed = (''.join(TABLE[(elapsed+i) % 5] for i, d in
                                        enumerate(bits) if d == '1'), elapsed+len(bits))
            actual = scan(elapsed, bits)
            self.assertEqual(actual, State((4+a+b) % 5, (1, 0, 1, 2, 1, 0)))
            self.assertEqual(replay('020', 1, a, b).released, actual)

    def test_grown_register(self):
        word = '00220220'
        for age in (1, 2, 3, 4, 5, 7, 13, 24):
            report = replay(word, age)
            expected = tuple(map(int, ''.join('1'*age+d for d in word)))
            self.assertEqual(report.released, State(1, expected))
            output = tuple(((2 if d == '2' else 3)+age*j) % 5 for j, d in enumerate(word, 1))
            self.assertEqual(report.readback, State((1+len(word)*age) % 5, output))
            self.assertEqual(report.initial_bits, 4+5*len(word)+10*6**(3*age-1))

    def test_all_masks(self):
        self.assertEqual(len(MARKERS), 32)
        for m, word in enumerate(MARKERS):
            for age in range(1, 6):
                expected = 'exhausted' if m >> (age % 5) & 1 else 'live'
                self.assertEqual(replay(word, age).outcome, expected, (m, age))
            for a, b in [(0, 0), (0, 1), (1, 0)]:
                self.assertEqual(replay(word, 2, a, b).outcome, 'live')

    def test_launch(self):
        for bits, age in product(('', '0', '1', '001', '01011010', '1011101100'), (5, 10)):
            word = program(bits)
            self.assertEqual(sweeps(word, age, True, True, 3*age+3), scan(0, bits))
            for a, b in [(0, 0), (0, 1), (1, 0)]:
                self.assertEqual(replay(word, age, a, b).outcome, 'live')

    def test_bad_installation(self):
        for word, age in [('', 1), ('1', 2), ('02', 0)]:
            with self.assertRaises(ValueError):
                install(word, age, 1, 1)
