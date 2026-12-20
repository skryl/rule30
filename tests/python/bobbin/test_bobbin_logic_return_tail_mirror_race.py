"""Independent checks of expiry timing and source outcomes with unequal clocks."""
from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_race import (
    LEFT, RIGHT, MARKERS, install, lift, program, replay,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan
from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE


def prefix(word, n):
    return ''.join('1'*n+d for d in word)


class Race(unittest.TestCase):
    def test_direct(self):
        raw, node = install('2020', 1, 1)
        t, word = 0, raw.bits(node)
        expected = '2020'+lift(lift(lift(LEFT)+'3'))+lift(lift(lift(RIGHT)+'3'))
        self.assertEqual(scan(0, word), (4, tuple(map(int, expected))))
        for _ in range(3):
            word, t = (''.join(TABLE[(t+i) % 5] for i, b in enumerate(word) if b == '1'),
                       t+len(word))
        self.assertEqual(scan(t, word), (1, tuple(map(int, '12101210'+LEFT+
            ''.join(str((int(d)+1) % 5) for d in RIGHT)))))

    def test_all_masks(self):
        self.assertEqual(len(MARKERS), 32)
        for m, word in enumerate(MARKERS):
            for age in range(1, 6):
                result = replay(word, age, age)
                self.assertEqual(result.memory, prefix(word, age))
                self.assertTrue(result.simultaneous)
                expected = 'exhausted' if m >> (age % 5) & 1 else 'live'
                self.assertEqual(result.outcome, expected, (m, age))

    def test_suppression(self):
        for word in ('0', '2', '020', MARKERS[31]):
            for a, b in ((1, 2), (2, 1), (5, 15), (16, 6), (18, 17)):
                result = replay(word, a, b)
                self.assertFalse(result.simultaneous)
                self.assertEqual(result.sweeps, 3*min(a, b)+1)
                self.assertEqual(result.memory, prefix(word, min(a, b)))
                self.assertEqual((result.cursor, result.outcome), (4, 'live'))

    def test_state_launch(self):
        for bits, age in product(('', '1', '10110', '0110011110011'), (5, 10)):
            raw, node = install(program(bits), age, age)
            elapsed = 0
            for _ in range(3*age+4):
                size = raw.length[node]
                raw, node = raw.sweep(node, elapsed % 5)
                elapsed += size
            self.assertEqual(scan(elapsed, raw.bits(node)), scan(0, bits))

    def test_bad_installation(self):
        for word, a, b in [('', 1, 1), ('1', 1, 2), ('02', 0, 1), ('22', 1, -1)]:
            with self.assertRaises(ValueError):
                replay(word, a, b)
