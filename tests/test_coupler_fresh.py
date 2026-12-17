import unittest
from itertools import product

from research.coupler.fresh.coupler_fresh import compile_pair, replay, store
from research.general.orbits.orbits import EXE


class FreshTests(unittest.TestCase):
    def test_reprogram(self):
        for a, b, c, d, v in product((0, 1), repeat=5):
            raw = 1 ^ (a & b) ^ v
            expected = (raw ^ (d & c), d ^ c)
            result = replay(7, a, b, c, d, v, east="011011100")
            self.assertEqual(result[1:], (raw, expected))

    def test_delay(self):
        args = (6, 1, 0, 1, 1, 0)
        self.assertEqual(replay(*args, delay=8)[1:], (1, (0, 0)))
        self.assertEqual(replay(*args, "python", delay=8, flip=True)[1:], (1, (1, 0)))

    def test_common_receiver(self):
        w = compile_pair((0, 1, 0), 0, 11, 1, 1, 0, 5)
        self.assertEqual((w.depth, w.delay, w.bits), (80, 551, (0, 1)))
        expected = ((0, 1, 0), (0, 1, 1))
        self.assertEqual(store(w)[1], expected)
        self.assertEqual(store(w, "python", flip=True)[1], expected[::-1])

    @unittest.skipUnless(EXE.is_file(), "native cones")
    def test_deeper(self):
        w = compile_pair((0, 1, 0), 16, 27, 0, 1, 1, 64)
        self.assertEqual((w.depth, w.delay, w.bits), (355, 1224, (1, 0)))
        expected = ((1, 0, 0), (1, 0, 1))
        self.assertEqual(store(w)[1], expected)
        self.assertEqual(store(w, flip=True)[1], expected[::-1])

    def test_limits(self):
        with self.assertRaises(ValueError):
            compile_pair((0, 1, 0), 2, 2, 1, 1, 0, 0)
        with self.assertRaises(ValueError):
            replay(16, 0, 1, 0, 1, 0)
