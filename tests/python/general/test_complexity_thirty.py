from random import Random
from unittest import TestCase

from research.general.complexity import thirty as t
from research.general.complexity.sweep import Branch


class ThirtyTest(TestCase):
    def test_table(self):
        t.verify()
        self.assertEqual(len(t.entries()), 59)
        self.assertEqual({row[2] for row in t.entries()}, set(range(4)))
        self.assertEqual((t.CAP, t.LENGTH), (948, 1897))
        self.assertEqual((t.TICKS, t.WIDTH, t.TICKS-t.WIDTH),
                         (207832320, 303439800, -95607480))

    def test_padding(self):
        for i in range(t.N):
            for a, b in ((0, 0), (0, 29), (29, 0), (i, i), (i, 29-i)):
                vertex = Branch(i, a, b)
                ops = t.actions(i, vertex)
                self.assertEqual(len(ops), t.LENGTH)
                self.assertEqual([op.key for op in ops if op.key is not None], [i])

    def test_long_jump(self):
        data = [0]*30
        layers = [[Branch(i, 29, 0) for i in range(30)]]*2
        self.assertEqual(t.run(layers, data), [29, 29])
        data[29] = 1
        self.assertEqual(t.run(layers, data), [29, 0])
        data[0] = 1
        self.assertEqual(t.run(layers, data), [0, 0])

    def test_execution(self):
        rng = Random(45384)
        self.assertEqual(t.run([], []), [])
        program = [[Branch(i, rng.randrange(30), rng.randrange(30))
                    for i in range(30)] for _ in range(12)]
        for _ in range(3):
            data = [rng.randrange(2) for _ in range(30)]
            states = []
            state = 0
            for layer in program:
                vertex = layer[state]
                state = vertex.high if data[vertex.key] else vertex.low
                states.append(state)
            self.assertEqual(t.run(program, data), states)

    def test_reject(self):
        with self.assertRaises(ValueError):
            t.actions(30, Branch(0, 1, 2))
        with self.assertRaises(ValueError):
            t.actions(25, Branch(0, 30, 2))
        with self.assertRaises(ValueError):
            t.run([[Branch(0, 1, 2)]*29], [1])
        with self.assertRaises(ValueError):
            t.run([[Branch(1, 1, 2)]*30], [0])
