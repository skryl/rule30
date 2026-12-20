from itertools import product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twin_twice import (
    DRAIN, KEEP, compact, layout, probe, read, square,
)
from research.general.orbits.orbits import sample


class TestOpposedTwice(TestCase):
    def test_natural_and_intervention(self):
        for k, b in product(range(3), (0, 1)):
            x = compact(k, b)
            i, j = 154*k+67, b*k
            natural = read(x, i+266)[1]
            self.assertEqual(natural.early, "110" if j == 1 else "101")
            self.assertEqual(natural.late, "1000" if j else "1111")
            self.assertEqual(natural.first_low, 0 if j == 1 else 265 if not j else i+265)
            for on, clear in product((0, 1), repeat=2):
                _, trial = read(x, i+266, enable=on, clear=clear)
                self.assertEqual(trial.first_low, 0 if not on else 265 if clear else i+265)
                self.assertEqual((trial.early, trial.late), (natural.early, natural.late))

    def test_raw_records(self):
        for k in range(3):
            x = compact(k)
            _, (early, late) = sample(x, [(2, -265, 268), (557, 5476, 174)])
            self.assertEqual(int(early, 2), DRAIN ^ (k == 1))
            self.assertEqual(int(late, 2), KEEP ^ (3 if k == 0 else 0))
            self.assertEqual(len(x.left), 268)
            self.assertEqual(x.left, compact(0).left)

    def test_copies(self):
        for k, count in enumerate((265, 0, 640)):
            x = compact(k)
            for r in (0, 1, 2, 3, 7, 12):
                _, v = read(x, count+1, repeat=r)
                self.assertEqual(v.pulses, "1"*count+"0")

    def test_reference(self):
        self.assertEqual(compact(0), square(0, 0, 0))
        x = compact(1)
        self.assertEqual(read(x, 5, backend="python")[1], read(x, 5)[1])
        self.assertEqual(probe(265), (4157, 3890, 1))
        for fn in (lambda: compact(-1), lambda: square(1, 2, 0), lambda: layout(0, 0, 0, 0, 11),
                   lambda: read(x, 1, enable=2), lambda: probe(0, -1)):
            with self.assertRaises(ValueError):
                fn()
