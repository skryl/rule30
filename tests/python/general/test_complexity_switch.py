from itertools import permutations, product
from unittest import TestCase

from research.general.complexity import switch as sw


class SwitchTest(TestCase):
    def test_offers(self):
        for i, x, b in product(range(15), range(17), range(2)):
            word = sw.offer(i, b)
            self.assertEqual(len(word), 76+6*i)
            self.assertEqual(sw.run(word, 0, x), (0, sw.follow([(i, b)], x)))
        self.assertRaises(ValueError, sw.run, [sw.REFLECT], 1, 0)
        self.assertRaises(ValueError, sw.run, ["-0"], 0, 0)

    def test_composition(self):
        for bits in product(range(2), repeat=7):
            panel = list(zip([0, 1, 2, 0, 2, 1, 0], bits))
            self.assertEqual(sw.execute(panel), (0, sw.follow(panel)))

    def test_permutation(self):
        for n in range(1, 6):
            for mapping in permutations(range(n)):
                moves = tuple(sw.layer(mapping))
                self.assertEqual([sw.follow(moves, i) for i in range(n)], list(mapping))

    def test_ord(self):
        for line in permutations((1, 2, 3)):
            succ = [0]*3
            for a, b in zip(line, line[1:]):
                succ[a-1] = b
            for s, t in permutations(line, 2):
                final = sw.follow(sw.ordered(succ, s, t))
                self.assertEqual(final > 0, line.index(s) < line.index(t))
