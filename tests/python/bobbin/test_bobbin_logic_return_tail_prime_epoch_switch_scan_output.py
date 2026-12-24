"""Repeated conditional rewrite and readback on a common physical installation."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_scan as scan
from research.general.orbits.orbits import EXE, sample


def program(x, y, data):
    cells = [(0, 1), (x, y)]
    if data:
        cells.append((y | (1-x), data[0]))
        cells.extend(zip(data, data[1:]))
    return cells


class OutputTest(TestCase):
    def check_relay(self, x, y, data, laps):
        word = program(x, y, data)
        width = 2*len(word)+1
        times = [4**len(word)*k for k in range(laps)]
        windows = [(t+j, t+j-width, width) for t in times for j in range(1, len(word)+2)]
        rows = [scan.install(word, c, west='01101') for c in range(2)]
        self.assertEqual(rows[0].data[:-1], rows[1].data[:-1])
        for c, row in enumerate(rows):
            _, raw = sample(row, windows)
            for i in range(laps):
                part = raw[i*(len(word)+1):(i+1)*(len(word)+1)]
                # The first row of this slice is one tick after the start.
                def ray(t, j):
                    return int(part[t-1][-j])

                self.assertEqual((ray(1, 3), ray(1, 2)), (1-c, c))
                self.assertEqual((ray(1, 4), ray(1, 4) ^ ray(1, 5)), (x, y))
                revised = y ^ (c & (1-x))
                self.assertEqual((ray(2, 4), ray(2, 4) ^ ray(2, 5)), (1-x, revised))
                self.assertEqual(ray(2, 3), 1)
                live = revised ^ x
                self.assertEqual(ray(3, 5), live)
                for j, bit in enumerate(data):
                    t = 3+j
                    r = 5+2*j
                    self.assertEqual((ray(t, r), ray(t, r+1), ray(t, r+2)), (live, 0, bit))
                    live ^= bit
                    self.assertEqual(ray(t+1, r+2), live)

    def test_repeated_two_destinations(self):
        for x, y, a, b in product(range(2), repeat=4):
            self.check_relay(x, y, [a, b], 3 if EXE.is_file() else 1)

    def test_long_chain(self):
        data = [((i*i+3*i) >> 2) & 1 for i in range(32)]
        for x, y in product(range(2), repeat=2):
            self.check_relay(x, y, data, 1)
