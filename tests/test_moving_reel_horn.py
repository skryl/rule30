import unittest

from research.moving_reel.horn.moving_reel_horn import deck, encode, replay
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import words


class HornTest(unittest.TestCase):
    def test_short(self):
        for u in words(4):
            with self.subTest(u=u):
                replay(u, "python")

    def test_live(self):
        a = replay("0000000000100", full=True)
        self.assertEqual(a.active, "0000010")
        self.assertEqual(a.output, "00111110000")
        self.assertEqual(a.third, "00100010000")
        self.assertIsNone(a.first)
        self.assertEqual(a.edit, 44)

    def test_probe(self):
        a = replay("010101")
        self.assertEqual(a.active, "00")
        self.assertEqual(a.first, 185)
        self.assertIsNone(a.edit)

    def test_phases(self):
        for n in range(8):
            v = "00"*n+"011100"
            u = "0".join(v)
            a = replay(u)
            self.assertEqual(a.active, v)
            self.assertIsNone(a.first)
            self.assertEqual(a.edit, 11*n+(46, 100, 22, 72)[n % 4])

    def test_halving(self):
        u = "101100101010"
        self.assertEqual(deck(u), "."+deck(u[::2]))
        x, y = encode(u), encode(u[::2])
        self.assertEqual(sample(x, [(11, -2000, 2200)])[1],
                         sample(y, [(0, -2000, 2200)])[1])
