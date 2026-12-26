"""Moving product, all-time NAND launches and sparse binary addresses."""

from itertools import product
from unittest import TestCase, skipUnless

from research.general.complexity import packet
from research.general.orbits.orbits import EXE, cone


class PacketTest(TestCase):
    def test_seven(self):
        for bits in product(range(2), repeat=5):
            u, v, r, f, g = bits
            x = packet.launch(*bits, 2)
            self.assertEqual(x.start, -5360)
            self.assertEqual(list(map(int, x.data)), [g, f, u, v, r, u, 0])
            self.assertEqual(x.left[::-1], packet.rotate(x.right, -7))

    def test_literals(self):
        idle = packet.tape('')
        for k in [0, 1, 2, 2**80]:
            for u, v in product(range(2), repeat=2):
                x = packet.pair(u, v, k)
                self.assertEqual(len(x.data), 2)
                j = -236-8576*k
                for i in range(j-68, j+70):
                    self.assertEqual(x[i], {j: u, j+1: v}.get(i, idle[i]))
                self.assertEqual(cone(x, -23, 89), cone(idle, -23, 89))

    def test_register(self):
        for k in (0, 2**80):
            for u, v, b, z in product(range(2), repeat=4):
                x = packet.program(u, v, b, z, k)
                y = packet.pair(u, v, k)
                a = y.start-11
                for j in range(a-69, a+83):
                    self.assertEqual(x[j], {a: b, a+1: z}.get(j, y[j]))
                if (b, z) == (0, 1):
                    self.assertEqual(cone(x, a-80, a+80), cone(y, a-80, a+80))

    def test_concatenation(self):
        s = '1101100010'
        x = packet.tape(s)
        self.assertEqual(len(x.data), 5*8576)
        for j in range(5):
            y = packet.pair(int(s[2*j]), int(s[2*j+1]), j)
            left = -245-8576*j
            self.assertEqual(cone(x, left, left+8576), cone(y, left, left+8576))
        self.assertEqual(cone(x, -50000, 9000), cone(packet.tape(s[2:], 1), -50000, 9000))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            packet.tape('1')
        with self.assertRaises(ValueError):
            packet.tape('01a0')
        with self.assertRaises(ValueError):
            packet.pair(1, 2, 0)
        with self.assertRaises(ValueError):
            packet.launch(1, 1, 0, 0, 0, -1)
        with self.assertRaises(ValueError):
            packet.prefix(-1, 'auto')

    @skipUnless(EXE.is_file() and packet.INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_orbits(self):
        packet.replay()
