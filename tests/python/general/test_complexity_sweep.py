from itertools import product
from random import Random
from unittest import TestCase

from research.general.complexity.sweep import Branch, DEMO, code, trace, visit


class TestSweep(TestCase):
    def test_all_local_choices(self):
        for n in range(1, 7):
            for index, low, high in product(range(n), repeat=3):
                block = code(n, index, Branch(0, low, high))
                self.assertEqual(len(block), 2*n+2)
                self.assertEqual([o.key for o in block if o.key is not None], [0])
                for bit, dest in enumerate((low, high)):
                    for start in range(2*n):
                        actual = visit(start, block, (bit,))
                        expected = start-1 if start else n-1-index+dest
                        self.assertEqual(actual, expected)

    def test_merged_branches(self):
        rng = Random(30)
        for n in (1, 2, 3, 4, 5, 9, 17):
            for _ in range(4):
                layers = [[Branch(rng.randrange(6), rng.randrange(n), rng.randrange(n))
                           for _ in range(n)] for _ in range(23)]
                bits = [rng.randrange(2) for _ in range(6)]
                state = rng.randrange(n)
                counts = list(trace(layers, bits, state))
                for layer, seen in zip(layers, counts[n-1::n], strict=True):
                    b = layer[state]
                    state = b.high if bits[b.key] else b.low
                    self.assertEqual(seen, state)

    def test_demo(self):
        for bits in product(range(2), repeat=3):
            counts = list(trace(DEMO, bits))
            self.assertEqual(counts[-1] == 0, bool(bits[0] ^ bits[1] ^ bits[2]))

    def test_reject_negative_and_bad_address(self):
        for a in (Branch(-1, 1, 2), Branch(0, 1, 3), Branch(0, -1, 2)):
            with self.assertRaises(ValueError):
                code(3, 1, a)
        with self.assertRaises(ValueError):
            list(trace(DEMO, (0,)))
