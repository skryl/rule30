from itertools import product
import unittest

from research.bobbin.cascade.bobbin_cascade import CARDS, Queue, State, cascade, codebook, page, recover, stack, step
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import pop


class CascadeTests(unittest.TestCase):
    def test_commutes(self):
        for n in range(1, 5):
            for p, *w in product(range(5), repeat=4):
                s = State(p, tuple(w))
                z = stack(n, s)
                self.assertEqual(recover(z), s)
                self.assertEqual(step(z), stack(n, pop(s)))

    def test_invalid(self):
        self.assertIsNone(recover(Queue((0, 1), (0,))))
        with self.assertRaises(ValueError):
            stack(0, State(0, ()))
        with self.assertRaises(ValueError):
            list(page("2"))

    def test_labels(self):
        self.assertEqual(len(codebook()), 50)
        for bits in ("", "01", "1"*50, "010111"*12):
            data = list(page(bits))
            self.assertEqual([z[2] for z in data], list(map(int, bits)))
            phases = [z[:2] for z in data]
            self.assertEqual(len(set(phases)), min(25, len(bits)))
            self.assertEqual(phases[25:], phases[:-25])
            for p in phases:
                self.assertEqual(cascade(p, CARDS[0]).phases, cascade(p, CARDS[1]).phases)
