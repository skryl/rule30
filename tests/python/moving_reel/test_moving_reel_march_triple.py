import unittest
from itertools import product

from research.moving_reel.march_triple.moving_reel_march_triple import RECORD, action, install, ports, replay


class MarchTripleTest(unittest.TestCase):
    def test_literal_inputs(self):
        x = install(0, 0, 0, 3)
        for bits in product(range(2), repeat=3):
            y = install(*bits, 3)
            self.assertEqual([j for j in range(-480, 60) if x[j] != y[j]],
                             [i for i, v in zip((26, 29, 32), bits) if v])

    def test_all_records(self):
        self.assertEqual(len(set(RECORD)), 8)
        self.assertEqual({x % (1 << 26) for x in RECORD}, {0x2dd284a})
        self.assertEqual({ports(*v) for v in product(range(2), repeat=3)},
                         set(product(range(2), repeat=3)))
        for a, b, c in product(range(2), repeat=3):
            s = ports(a, b, c)
            self.assertEqual(action(*s), ports(1-a, b, b ^ c))
            self.assertEqual(action(*action(*s)), s)

    def test_indefinite_field(self):
        for v in product(range(2), repeat=3):
            s = replay(*v, 4, east="110011011101001110010")
            self.assertEqual(len(s.samples), 9)
            self.assertEqual(s.samples[::2], (s.samples[0],)*5)
            self.assertEqual(s.samples[1::2], (s.samples[1],)*4)
            self.assertNotEqual(s.samples[0], s.samples[1])

    def test_controlled_exit(self):
        for a, b, c in product(range(2), repeat=3):
            s = replay(a, b, c, 2*b+c, a+2*c, east="00101111111001100011")
            y = int(not (b or c))
            self.assertEqual(s.released, f"{a ^ y}{a}")
            self.assertEqual(s.returned, f"{a}{y}")

    def test_full(self):
        s = replay(1, 0, 0, 2, 3, full=True)
        self.assertEqual((s.last_tick, s.last_origin), (894, -409))
        self.assertEqual((s.released, s.returned), ("01", "11"))

    def test_invalid(self):
        for args in ((0, 1, 2, 0), (0, 0, 0, -1), (0, 0, 0, 1, -1)):
            with self.assertRaises(ValueError):
                replay(*args)
        with self.assertRaises(ValueError):
            replay(0, 1, 1, 0, full=True)
