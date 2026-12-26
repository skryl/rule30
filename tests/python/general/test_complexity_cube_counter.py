"""Constant backgrounds, literal inputs and physical register replays."""

from itertools import product
from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.complexity import cube_counter as counter
from research.general.orbits.orbits import EXE


class CounterTest(TestCase):
    def test_words(self):
        for up, q, c in product(range(2), repeat=3):
            s = counter.triple(up, q, c)
            self.assertEqual(len(s), 35)
            self.assertEqual(int(s[::-1], 2), 0x195F5B800 ^ c ^ (0x700*up) ^ (0x1000*q))
            self.assertEqual(s[6:], counter.register(up, q, 0))
        for up, q, b in product(range(2), range(2), range(4)):
            s = counter.register(up, q, b)
            self.assertEqual(s[6:], counter.packet(0, 1, 0, q, 0)[2:])
            self.assertEqual(s[:2], format(b, '02b'))

    def test_increments(self):
        for bits in product(range(2), repeat=4):
            a = counter.amount(*bits)
            self.assertEqual(a == 1, bits[:3] == (0, 1, 0))
            self.assertIn(a, (0, 1, 2))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            counter.register(0, 1, 4)
        with self.assertRaises(ValueError):
            counter.packet(0, 0, 0, 1, -1)
        with self.assertRaises(ValueError):
            counter.triple(2, 0, 0)
        with self.assertRaises(ValueError):
            counter.board(1, 1, 1, -1)
        with self.assertRaises(ValueError):
            counter.receiver(0, -1)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), 'build orbit_fast and preload_fast')
    def test_guard(self):
        x = counter.board(1, 1, 0)
        y = counter.board(0, 0, 1)
        t = counter.TRIPLE
        self.assertEqual(len(x.data), 3*t+35)
        self.assertEqual(x.data[:-35], y.data[:-35])
        self.assertEqual((x.start, x.left, x.right), (-4*t-1, '10', counter.right()))
        self.assertEqual(x[-t-1], 0)
        self.assertEqual(y[-t-1], 1)
        self.assertEqual(len(counter.receiver(0).data), 3*30993+29)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), 'build orbit_fast and preload_fast')
    def test_selector(self):
        x = counter.selector(1, 1, 0, 1)
        y = counter.selector(1, 1, 0, 0)
        self.assertEqual(x, counter.board(1, 1, 0))
        self.assertEqual(x.data[:-36], y.data[:-36])
        self.assertEqual(x.data[-35:], y.data[-35:])
        self.assertEqual((x.data[-36], y.data[-36]), ('1', '0'))
        for bits in ((0, 1, 0, 0), (1, 1, 1, 0), (1, 1, 0, 0), (1, 1, 0, 1)):
            counter.check_selector(*bits, 'auto')

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), 'build orbit_fast and preload_fast')
    def test_both_decisions(self):
        for c in (0, 1):
            counter.check_receiver(c, 'auto')
            counter.check_triple(1, 1, c, 'auto', False)
            counter.check_triple(0, 1, c, 'auto', False)
