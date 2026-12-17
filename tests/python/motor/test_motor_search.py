from itertools import product
from random import Random
import unittest

from research.motor.loop import motor_loop
from research.motor.search import motor_search as search


ROWS = tuple(product(range(4), repeat=3))


class MotorSearch(unittest.TestCase):
    def test_independent_inputs(self):
        zero = search.boot(0, 0, 0)
        for i, site in enumerate((178, 198, 460, 485, 729, 854)):
            args = [0, 0, 0]
            args[i//2] = 2-(i % 2)
            self.assertEqual(search.boot(*args) ^ zero, 1 << (site-111))
        self.assertEqual(search.boot(0, 0, 0, 29) ^ zero, 29 << 2120)
        for args in ((0, 0, 0, -1), (0, 4, 1, 0), (-1, 3, 1, 0)):
            with self.assertRaises(ValueError):
                search.boot(*args)

    def test_every_launch(self):
        for a, b, c in ROWS:
            result = search.replay(a, b, c)
            index = 0 if a else 1 if b else 2 if c else 3
            self.assertEqual(result.visits, ((169, 123, 183, 134),
                             (983, 197, 997, 208), (1841, 275, 1855, 286))[:index+1])
            self.assertEqual(result.resets, (7, 44, 83, 85)[index])
            if (a or b or c) in (1, 2):
                self.assertTrue(result.turn)
                self.assertEqual(result.signal_tick, (532, 1628, 2760)[index])
            else:
                self.assertFalse(result.turn)
                self.assertIsNone(result.signal_tick)

    def test_every_reached_intervention(self):
        count = 0
        for row in ROWS:
            for stage, pair in enumerate(row):
                self.assertEqual(search.diagnostic(*row, stage), bool(pair))
                count += 1
                if pair:
                    break
        self.assertEqual(count, 84)
        for args in ((1, 0, 0, 1), (0, 3, 2, 2), (0, 0, 0, -1), (0, 0, 0, 3)):
            with self.assertRaises(ValueError):
                search.diagnostic(*args)

    def test_suffixes_and_reference(self):
        rng = Random(743)
        for row in ((2, 3, 1), (0, 2, 1), (0, 0, 2), (0, 0, 3), (0, 0, 0)):
            suffix = 1 | rng.getrandbits(673)
            result = search.replay(*row, suffix)
            ref = search.replay(*row, suffix, backend="python")
            self.assertEqual(result.signal_tick, ref.signal_tick)
            self.assertEqual(result.turn, (row[0] or row[1] or row[2]) in (1, 2))
            i = len(result.visits)-1
            self.assertEqual(search.diagnostic(*row, i, suffix), bool(row[i]))

    def test_whole_payload_inverse(self):
        original = x = search.boot(0, 0, 0)
        for _ in range(85):
            self.assertTrue(motor_loop.enabled(x))
            x = motor_loop.payload(x)
        self.assertFalse(motor_loop.enabled(x))
        self.assertEqual(x.bit_length(), original.bit_length()+1700)
        for _ in range(85):
            x = motor_loop.previous(x)
        self.assertEqual(x, original)
