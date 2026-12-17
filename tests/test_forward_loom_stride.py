import unittest
from itertools import product

from research.compass_queue.overview.compass_queue import launch
from research.forward_loom.duel.forward_loom_duel import schedule
from research.forward_loom.stride.forward_loom_stride import common, distance, interpret, template, ticks


class StrideTest(unittest.TestCase):
    def test_common_contact(self):
        for frames in (4, 5, 8, 12, 24):
            length = 14*frames
            epochs = set()
            for m, b in product(range(frames-3), range(2)):
                n = frames-4-m
                s = schedule(m, n, b)
                self.assertEqual((s.contact >> 28) % 4, 3)
                f = interpret(length, m, b)
                self.assertEqual(f % 4, 1)
                epochs.add(f*s.contact)
                residue = 1 << (s.address+2)
                self.assertEqual((f*launch(0, s.word)-template(length, b)) % residue, 0)
                self.assertEqual((template(length, b)+common(length)) % residue,
                                 launch(s.address, s.payload) % residue)
                self.assertLessEqual(s.budget*f, distance(length, m, 0)//2)
            self.assertEqual(epochs, {ticks(length)})

    def test_arms(self):
        for m, n, p in product(range(6), range(6), range(2)):
            length = 14*(m+n+4)
            j, k = distance(length, m, p), distance(length, n, p)
            self.assertEqual(j-k, 2*(m-n))
            self.assertEqual(j % 2, p)
            self.assertEqual(template(length, 1)-template(length, 0),
                             1 << (3*(length+3)+1))

    def test_invalid(self):
        for length in (28, 43, 61):
            with self.assertRaises(ValueError):
                common(length)
        with self.assertRaises(ValueError):
            template(56, 2)
