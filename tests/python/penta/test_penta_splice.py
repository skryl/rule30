from itertools import product
from random import Random
from unittest import TestCase

from research.penta.splice.penta_splice import replay, seed


class SpliceTests(TestCase):
    def test_table_and_intervention(self):
        for p, b, d in product(range(2), repeat=3):
            e = (d | b) ^ (1-p)
            q = 143577 + 32*p + ((b | d) << 18)
            self.assertEqual(replay([(p, b)], d)[1:], ([d, e], [q]))
            self.assertEqual(replay([(p, b)], d, edit=0)[1:], ([d, 1-e], [q]))

    def test_one_initial_change(self):
        program = [(1, 0), (0, 0), (0, 0), (1, 0)]
        a, b = (seed(program, d) for d in range(2))
        self.assertEqual(a.start, -368)
        self.assertEqual(a.data[:-1], b.data[:-1])
        self.assertNotEqual(a.data[-1], b.data[-1])
        self.assertEqual(replay(program, 0)[1], [0, 0, 1, 0, 0])
        self.assertEqual(replay(program, 1)[1], [1, 1, 0, 1, 1])
        self.assertEqual(replay(program, 0, edit=1)[1], [0, 0, 0, 1, 1])

    def test_full_program(self):
        rng = Random(350)
        program = [(rng.randrange(2), rng.randrange(2)) for _ in range(48)]
        noise = "".join(rng.choices("01", k=2400))
        actual = replay(program, 0, east=noise)
        self.assertEqual(actual[1:], replay(program, 0)[1:])
        self.assertEqual(actual[1][:5], replay(program[:4], 0, "python")[1])

    def test_later_reset(self):
        program = [(1, 0)]*7+[(0, 1), (0, 0)]
        self.assertEqual(replay(program, 0, edit=0)[1], [0]+[1]*7+[0, 1])
        self.assertEqual(replay([], 1)[1:], ([1], []))
        with self.assertRaises(ValueError):
            replay([], 1, edit=0)
