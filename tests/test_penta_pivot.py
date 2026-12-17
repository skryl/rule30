from itertools import permutations, product
from unittest import TestCase

from research.penta.pivot.penta_pivot import ACTION, CHANGED, library, original, replay
from research.two_feedback.five.two_feedback_five import MAPS


class PivotTests(TestCase):
    def test_every_table(self):
        self.assertEqual(set(library()), set(permutations(range(5))))
        for table, word in library().items():
            self.assertEqual(len(word), 11)
            for s in range(5):
                t = s
                for b in word:
                    t = ACTION[b][t]
                self.assertEqual(t, table[s])

    def test_all_edges(self):
        for b, s in product(range(2), range(5)):
            with self.subTest(b=b, s=s):
                self.assertNotEqual(ACTION[b][s], CHANGED[b][s])
                self.assertEqual(replay((b,), s, east="101001101"*4)[1][-1], ACTION[b][s])
                self.assertEqual(replay((b,), s, edit=0)[1][-1], CHANGED[b][s])
                self.assertEqual(replay(original(b), s)[1][-1], MAPS[b][s])

    def test_changing_one_cell(self):
        program = library()[(3, 4, 1, 2, 0)]
        clean = replay(program, 3)[1]
        for i in range(len(program)):
            edited = replay(program, 3, edit=i)[1]
            self.assertEqual(clean[:i+1], edited[:i+1])
            self.assertTrue(all(a != b for a, b in zip(clean[i+1:], edited[i+1:])))
        self.assertEqual(clean, replay(program, 3, "python")[1])
        self.assertEqual(replay((), 1)[1], [1])
        with self.assertRaises(ValueError):
            replay(program, 5)
