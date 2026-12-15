import unittest
from itertools import product

from compass_queue import launch
from compass_queue_flare_focus import raw_origin
from forward_loom_duel import schedule
from forward_loom_reader import decode, launch_read, reference
from forward_loom_stride import interpret
from rule30 import Program
from sparse_tag import PROGRAM


class ReaderTest(unittest.TestCase):
    def test_launch(self):
        for k in range(8):
            for word in map("".join, product("01", repeat=k)):
                for i in (0, 1, 14, 19, 101):
                    self.assertEqual(launch_read(launch(3*i, word), 14), (i, i % 14, word))

    def test_malformed(self):
        for z in (-1, 0, 2, 3, 4):
            with self.assertRaises(ValueError):
                launch_read(z, 14)

    def test_source(self):
        for m, n, b in product(range(3), range(3), (0, 1)):
            plan = schedule(m, n, b)
            rate = interpret(len(plan.word), m, b) << 28
            for i, (phase, tape) in enumerate(PROGRAM.states(plan.word, 200)):
                tick = rate*(launch(3*i, tape)-launch(0, plan.word))
                self.assertEqual(decode(m, n, b, tick), (i, phase, tape))

    def test_last_digit(self):
        q = raw_origin(Program(("1", "")))
        for j in range(8):
            shift = q.period << j
            for t in range(2*shift):
                a, b = reference(q, j, t), reference(q, j, t+shift)
                self.assertEqual(a[:-1], b[:-1])
                self.assertNotEqual(a[-1], b[-1])
                self.assertEqual(reference(q, j, t+2*shift), a)
