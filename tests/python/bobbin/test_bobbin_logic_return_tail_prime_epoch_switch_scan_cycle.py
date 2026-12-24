"""Repeated live control on free data and on the growing seven-site relay."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_scan as scan
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row


def observe(bits):
    d, b, a = map(int, bits)
    return 1-a, a ^ b, 1-d


def advance(c, l, h, d):
    l ^= c
    return l, h ^ (1-l), d ^ (1-h)


def apply(word, a, h):
    # Decide the write directly, then reconstruct the outgoing state.
    out = []
    for x, y in word:
        if a:
            x ^= 1
        else:
            x ^= h
            y ^= x
        out.append((x, y))
        a, h = y ^ x, x
    return out


class CycleTest(TestCase):
    def test_free_data(self):
        for l, h, d, x, y in product(range(2), repeat=5):
            word = [(0, 1), (0, l), (h, d), (x, y)]
            for c in range(2):
                row = scan.install(word, c, west='101')
                windows = [(2*t, 2*t-9, 9) for t in range(17)]
                _, raw = sample(row, windows)
                digits = l, h, d
                tail = word[2:]
                for bits in raw:
                    self.assertEqual(observe(bits[2:5]), digits)
                    full = [(0, 1), (0, digits[0])] + tail
                    self.assertEqual(scan.read(bits), (c, scan.simultaneous(full)))
                    digits = advance(c, *digits)
                    b = digits[0]
                    tail = apply(apply(tail, 1-b, 1), b, 0)

    def test_seven(self):
        size = 4096 if EXE.is_file() else 48
        windows = []
        for t in range(2*size):
            windows.append((t, -8-t, 3))
            if t % 2 == 0:
                windows.append((t, t-7, 3))
        for c in range(2):
            _, raw = sample(Row(f'110110{c}', -7), windows)
            out = iter(raw)
            digits = 1, 1, 0
            for tick in range(2*size):
                self.assertEqual(next(out), '011')
                if tick % 2 == 0:
                    self.assertEqual(observe(next(out)), digits)
                    self.assertEqual(digits[0]+2*digits[1], (3+c*(tick//2)) % 4)
                    digits = advance(c, *digits)
